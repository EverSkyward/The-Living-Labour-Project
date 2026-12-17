"""python3 verify.py [--record]：构建、审计 Lean 环境并独立复算数据。"""
import argparse
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from collections import Counter
from urllib.parse import quote


ROOT = Path(__file__).resolve().parent
LEAN_VERSION = '4.24.0'
TOOLCHAIN = 'leanprover/lean4:v' + LEAN_VERSION
MATHLIB_REV = 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7'
FORBIDDEN = re.compile(
    r'\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|'
    r'bv_decide|bv_check|ofReduceBool|ofReduceNat|warn\.sorry|debug\.skipKernelTC|'
    r'debug\.proofAsSorry)\b|\+\s*native\b|\bnative\s*:=\s*true\b'
)
AUDIT_SCOPE = (
    '范围：审计 Praxis 入口导入的全部项目模块及其持久常量，'
    '包括私有声明和生成辅助项；传递检查证明与定义的公理依赖。'
    '临时 example 随构建检查，但其未持久化的证明不参与常量审计或索引。'
    '源码禁用词扫描及构建警告检查是补充防线；'
    '词法扫描也检查注释和字符串，不能代替语义审计。'
    '本流程未独立重验外部库或 Lean 内核。'
)


def run(*cmd, lean=False):
    result = subprocess.run(cmd, encoding='utf8', stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode or (lean and re.search(r'\b(?:warning|error):', result.stdout)):
        print(result.stdout)
        raise SystemExit('验证失败：' + ' '.join(cmd))
    return result.stdout.strip()


def ensure(ok, msg):
    if not ok:
        raise SystemExit(msg)


def check_sources(sources):
    for file in sources:
        text = file.read_text(encoding='utf8')
        found = FORBIDDEN.search(text)
        if found:
            line = text.count('\n', 0, found.start()) + 1
            raise SystemExit(f'{file}:{line}：源码出现未许可构造 {found[0]}')


def audit(local):
    data = json.loads(run('lake', 'env', 'lean', '-t0', 'Audit.lean', lean=True))
    imports = {row['name']: sorted(set(row['imports'])) for row in data['modules']}
    missing = sorted(local.keys() - imports.keys())
    extra = sorted(imports.keys() - local.keys())
    ensure(not (missing or extra),
           f'Praxis 导入与本地模块不一致；未导入：{missing}；无对应源码：{extra}')
    index = sorted(data['theorems'], key=lambda row: (row['module'], row['line'], row['name']))
    return imports, index, data['constants'], data['axioms']


def axiom_list(names):
    return ', '.join(names) if names else '无'


def classify(index):
    """Human judgments; name changes and missing/new entries require review."""
    with Path('声明分类-b3f6325.csv').open(encoding='utf-8-sig', newline='') as file:
        reader = csv.reader(file)
        next(reader)
        base = {r[0]: r[1] for r in reader}
    ensure(len(base) == 196, '历史分类表缺项')
    base['Mediation.machine_arithmetic'] = base.pop('Mediation.machine')
    base['Mediation.annual_order'] = base.pop('Mediation.annual')
    with Path('新增声明分类.csv').open(encoding='utf8', newline='') as file:
        for r in csv.DictReader(file):
            key = r['名称']
            ensure(key not in base and r['主类'] in list('ABCDEF') and r['判断理由'],
                   f'新分类重复或无效：{key}')
            base[key] = r['主类']
    for row in index:
        key = row['name'].removeprefix('Praxis.')
        ensure(key in base, f'尚未人工分类：{key}')
        row['kind'] = base.pop(key)
    ensure(not base, f'未在当前公开索引中找到：{list(base)}')


def proof_index(local, imports, index):
    counts = Counter(r['kind'] for r in index)
    lines = [
        '# 证明索引', '',
        '以下列出 Lean 环境中有独立声明名源码位置的公开定理和引理及其传递公理依赖。'
        '私有声明、投影和生成辅助项不列入索引。', '',
        '按主要用途人工分类，非难度或独立发现计数。[分类与修订说明](评议与复核.md)', '',
        f"A 恒等与改写 {counts['A']} · B 指定算例 {counts['B']} · C 反例与分离 {counts['C']} · "
        f"D 条件判据与可行性 {counts['D']} · E 递推与累计 {counts['E']} · F 分析与极限 {counts['F']}", '',
        '## 项目模块依赖', '',
        '箭头从导入者指向被导入者；只显示项目模块的直接导入。', '',
        '```mermaid', 'graph TD',
    ]
    node_ids = {module: f'm{i}' for i, module in enumerate(sorted(imports))}
    for module, node in node_ids.items():
        lines.append(f'  {node}["{module}"]')
    for module, node in node_ids.items():
        for dependency in imports[module]:
            lines.append(f'  {node} --> {node_ids[dependency]}')
    lines.extend(['```', ''])
    previous = None
    for row in index:
        module = row['module']
        if module != previous:
            if previous is not None:
                lines.append('')
            lines.extend([f'## {module}', ''])
            previous = module
        path = quote(local[module].as_posix())
        line = row['line']
        axioms = axiom_list(row['axioms'])
        lines.append(f"- [`{row['name']}`]({path}#L{line}) · {row['kind']} · 第 {line} 行 · 公理：{axioms}")
    return '\n'.join(lines) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='写入复核记录、证明索引和校验值')
    args = parser.parse_args()
    os.chdir(ROOT)

    sources = [Path('Praxis.lean'), *sorted(Path('Praxis').rglob('*.lean'))]
    local = {f.with_suffix('').as_posix().replace('/', '.'): f for f in sources}
    ensure(len(local) == len(sources), '本地 Lean 模块名重复')
    check_sources(sources)
    ensure(Path('lean-toolchain').read_text(encoding='utf8').strip() == TOOLCHAIN,
           'lean-toolchain 与固定版本不同')
    packages = json.loads(Path('lake-manifest.json').read_text(encoding='utf8'))['packages']
    ensure([pkg['rev'] for pkg in packages if pkg['name'] == 'mathlib'] == [MATHLIB_REV],
           'lake-manifest.json 中的 mathlib 与固定版本不同')
    version = run('lake', 'env', 'lean', '--version', lean=True)
    ensure(re.search(rf'\bversion {re.escape(LEAN_VERSION)}(?=,|\s|$)', version), version)
    run('lake', 'build', lean=True)
    for pkg in packages:
        checkout = str(Path('.lake/packages') / pkg['name'])
        ensure(pkg['type'] == 'git' and run('git', '-C', checkout, 'rev-parse', 'HEAD') == pkg['rev'],
               f"{pkg['name']} 与锁定版本不同")
        ensure(not run('git', '-C', checkout, 'status', '--porcelain', '--untracked-files=no'),
               f"{pkg['name']} 含本地跟踪改动")
    imports, index, constants, axioms = audit(local)
    classify(index)

    print(run(sys.executable, 'replay.py'))
    tests = run(sys.executable, '-m', 'unittest', 'discover', '-s', 'tests')
    ensure(re.search(r'Ran [1-9]\d* tests?\b', tests), '未运行任何测试')
    print(tests)
    results = [
        f'Lean: {LEAN_VERSION}',
        f'mathlib: {MATHLIB_REV}',
        f'依赖：{len(packages)} 个 Git 版本与 lake-manifest.json 一致，跟踪文件无改动。',
        'Lake 构建通过。',
        f'Praxis 项目模块 {len(imports)}（含入口）；'
        f'持久常量 {constants}；索引定理和引理 {len(index)}。',
        '全部持久常量的传递公理依赖并集：' + axiom_list(axioms),
        AUDIT_SCOPE,
        'replay.py 复算及数据比对通过。',
        'unittest discover -s tests 通过。',
    ]
    print('\n'.join(results))
    dependencies = [f"{row['name']} · 公理：{axiom_list(row['axioms'])}" for row in index]
    report = '\n'.join(results + ['', '公开定理和引理逐条传递公理依赖：', *dependencies]) + '\n'
    inputs = sorted(sources + [
        Path('Audit.lean'), Path('lake-manifest.json'), Path('lakefile.toml'),
        Path('lean-toolchain'), Path('交割与改投.csv'), Path('生产与实现.csv'),
        Path('订单与支付.jsonl'), Path('benchmark.py'), Path('production.py'),
        Path('replay.py'), Path('verify.py'), *Path('tests').rglob('*.py'),
        Path('声明分类-b3f6325.csv'), Path('新增声明分类.csv'), Path('.github/workflows/verify.yml'),
    ], key=lambda file: file.as_posix())
    checksum = ''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.as_posix()}\n'
                       for f in inputs)
    outputs = {
        Path('证明源码.sha256'): checksum,
        Path('证明索引.md'): proof_index(local, imports, index),
        Path('复核记录.txt'): report,
    }
    for path, content in outputs.items():
        if args.record:
            path.write_bytes(content.encode('utf8'))
        else:
            ensure(path.is_file() and path.read_text(encoding='utf8') == content,
                   f'{path} 与本次复核结果不同')


if __name__ == '__main__':
    main()
