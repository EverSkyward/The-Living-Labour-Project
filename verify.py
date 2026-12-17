"""python3 verify.py [--record]：验证 Lean 入口、公开定理依赖及精确复算。"""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
os.chdir(root)
record = '--record' in sys.argv
files = sorted(Path('Praxis').glob('*.lean'))
sources = [Path('Praxis.lean')] + files
local = {f.with_suffix('').as_posix().replace('/', '.'): f for f in sources}
expected = 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}


def run(*cmd):
    result = subprocess.run(cmd, encoding='utf8', stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode or re.search(r'\b(?:warning|error):', result.stdout):
        print(result.stdout)
        raise SystemExit('验证失败：' + ' '.join(cmd))
    return result.stdout.strip()


def ensure(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def audit():
    visited = set()
    index = {}

    def visit(name):
        if name in visited:
            return
        visited.add(name)
        f = local[name]
        text = f.read_text(encoding='utf8')
        for module in re.findall(r'^import\s+(\S+)', text, re.M):
            if module.startswith('Mathlib.'):
                continue
            ensure(module in local, module)
            visit(module)
        ensure(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',
                             text), '源码出现未许可构造：' + str(f))
        ns = re.findall(r'^namespace (\S+)', text, re.M)
        ensure(len(ns) <= 1, name)
        for num, line in enumerate(text.splitlines(), 1):
            found = re.match(r'^(?:theorem|lemma)\s+(\S+)', line)
            if found:
                key = ns[0] + '.' + found[1]
                ensure(key not in index, key)
                index[key] = (f, num)
    visit('Praxis')
    ensure(visited == set(local), visited ^ set(local))
    return dict(sorted(index.items()))


def main():
    results = []
    index = audit()
    pin = json.loads(Path('lake-manifest.json').read_text())['packages']
    ensure([k['rev'] for k in pin if k['name'] == 'mathlib'] == [expected], 'mathlib pin')
    version = run('lake', 'env', 'lean', '--version')
    ensure('version 4.24.0' in version, version)
    results.append(version)
    results.append('mathlib: ' + expected)
    results.append(run('lake', 'build').splitlines()[-1])
    ensure(run('git', '-C', '.lake/packages/mathlib', 'rev-parse', 'HEAD') == expected,
           '本地 mathlib 与固定版本不同')
    with tempfile.TemporaryDirectory(dir='.') as temp:
        src = Path(temp) / 'Inspect.lean'
        src.write_text('import Praxis\n' + ''.join(f'#print axioms {n}\n' for n in index),
                       encoding='utf8')
        output = run('lake', 'env', 'lean', '-t0', str(src))
    pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    deps = {k: set(x.strip() for x in v.split(',') if x.strip())
            for k, v in re.findall(pattern, output)}
    ensure(deps.keys() == index.keys(), deps.keys() ^ index.keys())
    used = set().union(*deps.values())
    ensure(used <= allowed, used - allowed)
    results.append(f'Praxis/ 模块 {len(files)}；公开定理和引理 {len(index)}。')
    results.append('全部公开定理逐条 #print axioms，合并依赖：' + ', '.join(sorted(used)))
    results.append('依赖范围：本地重建及入口检查；非外部数学库的独立内核复核。')
    summary = run(sys.executable, 'replay.py')
    results.append(summary)
    print('\n'.join(results))
    if record:
        Path('复核记录.txt').write_text('\n'.join(results) + '\n\n' + output + '\n',
                                       encoding='utf8')
        lines = ['# 证明索引', '', '以下按入口可达的公开定理和引理计；私有辅助声明不重复计入。'
                 ' `Praxis` 为共同命名空间。', '']
        for f in files:
            thms = [(name, line) for name, (file, line) in index.items() if file == f]
            if thms:
                lines += ['## ' + f.stem, '']
                for name, line in thms:
                    lines += [f'- [`{name[7:]}`]({f}#L{line}) · 第 {line} 行']
                lines.append('')
        Path('证明索引.md').write_text('\n'.join(lines), encoding='utf8')
    tracked = sources + [Path(n) for n in ['lake-manifest.json', 'lakefile.toml',
               'lean-toolchain', 'replay.py', 'verify.py', '交割与改投.csv']]
    checksum = ''.join(f'{sha(f)}  {f}\n' for f in tracked)
    sums = Path('证明源码.sha256')
    if record:
        sums.write_text(checksum, encoding='utf8')
    else:
        ensure(checksum == sums.read_text(encoding='utf8'), '校验值与交付记录不同')


if __name__ == '__main__':
    main()
