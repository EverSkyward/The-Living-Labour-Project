#!/usr/bin/env python3
"""复算带实物和逐笔支付的实验、服务订单实验及原标量回归数据。"""
import argparse
import csv
import json
from dataclasses import asdict, replace
from decimal import localcontext
from fractions import Fraction as F
from io import StringIO
from pathlib import Path

import benchmark
from production import (BAKE, FARM, FIRMS, OWNERS, SHOP, WORKERS, Economy, Market,
                        Offer, require)


def expansion():
    # These are two explicitly different order books. The change after the third
    # date is an intervention, NOT an endogenous proof of convergence.
    first = Market(bread=(Offer(WORKERS, 6, F(70, 9)), Offer(OWNERS, 9, F(70, 9))),
                   retain=F(1))
    later = Market(bread=(Offer(WORKERS, 10, F(8)), Offer(OWNERS, 8, F(8))),
                   grain=(Offer(WORKERS, 10, F(1)), Offer(OWNERS, 2, F(1))))
    return [first]*3 + [later]*3


def runs():
    regular = Market()
    plans = expansion()
    return {
        "轮替": (False, [regular]*6),
        "留存扩产": (True, plans),
        "禁止新进入": (True, [replace(m, open_entry=False) for m in plans[:3]]),
        "公报迟一期": (True, [replace(m, lag=2) for m in plans[:3]]),
        "设备在途": (False, [Market(transit=2, horizon=4), regular, regular]),
        "谷物歉收": (False, [Market(farm=replace(regular.farm, batch=5)), regular]),
        "短单改手工": (False, [Market(horizon=2, manual_backup=True)]*3),
        "有偿保养": (False, [Market(service_pay=F(3), service_hours=1)]*2),
        "休息不足": (False, [Market(bakery=replace(regular.bakery, hours=13)), regular]),
        "照料挤占": (False, [Market(bread=(Offer(WORKERS, 6, F(8)), *regular.bread[1:]),
                                 home_hours=5), regular]),
        "工资偏离": (False, [Market(wages=(8, 12, 8)), regular]),
        "买主撤单": (False, [Market(bread=regular.bread[:1]), regular]),
        "赊购到期": (False, [Market(bread=(), supplier_credit=F(16)), regular]),
        "采购涨价": (False, [Market(grain_bid=F(2), grain=()), regular]),
        "订单换价": (True, [replace(plans[0], bread=regular.bread)]),
        "无形损耗": (False, [Market(workshop=replace(regular.workshop, normal_hours=5))]),
    }


def simulate():
    paths = {}
    for label, (growing, markets) in runs().items():
        world = Economy(growing)
        paths[label] = [world.step(market) for market in markets]
    return paths


def service_step(x, beta, substitute=False):
    """Praxis.Receipts: two services, non-identical units and funded orders."""
    require(F(1, 3) <= x <= F(1, 2) and 0 <= beta <= F(1, 3), "订单定理范围")
    qa, qb = 2*x, 3*(1-x)
    wa, wb = F(1, 2)+x/4, F(1, 4)+(1-x)/4
    if substitute:
        wa += 2*(x-F(1, 3))
        wb -= 2*(x-F(1, 3))
    oa, ob = x/2, F(1, 2)
    require(wa+wb == 1 and oa+ob <= 1 and min(wa, wb, oa, ob) >= 0, "买方资金不足")
    X, Y = wa+oa, wb+ob
    ra, rb = (X-x)/x, (Y-(1-x))/(1-x)
    switch = beta*x*(1-x)*(ra-rb)
    z = (X+switch)/(X+Y)
    payout = X+switch-z + (Y-switch-(1-z))
    require(min(X+switch-z, Y-switch-(1-z)) >= 0 and payout == oa+ob, "股东回款")
    require(X+Y == qa+qb/2 and X-x+Y-(1-x) == qa-x+qb/2-(1-x), "服务总量")
    return z, ra, rb, X/qa, Y/qb


def rows(paths):
    for label, path in paths.items():
        previous = {}
        for day in path:
            for i, good, unit in zip(FIRMS, ("谷物", "烤炉", "面包"), ("kg", "台", "个")):
                a = day.books[i]
                yield {
                    "场景": label, "期": day.date, "部门": good, "单位": unit,
                    "上工": " ".join(day.hired[i]), "私人工时": a.hours,
                    "新价值": a.living, "必要部分": a.necessary, "剩余价值": a.surplus,
                    "工资": a.payroll, "本期使用设备原价": a.fixed, "折旧": a.wear,
                    "机作批": a.powered, "手工批": a.manual, "含保养报酬": a.service_pay,
                    "用料购入成本": a.inputs, "转移价值": a.transferred,
                    "预付": a.advance, "成本": a.cost, "本期产量": a.output,
                    "产出价值": a.value, "本批已售": a.sold, "本批未售": a.output-a.sold,
                    "成交单价": day.prices[i] or "", "本批销售": a.invoice,
                    "旧货销售": a.old_sales, "旧货销售成本": a.old_cost,
                    "新旧货即收": a.collected, "前债回款": a.released,
                    "本批实现利润": a.profit, "本批利润率": a.rate,
                    "本期预付较上期变化": a.advance-previous[i] if i in previous else "",
                    "拟认购": day.planned.get(i, 0), "期内追加认购": day.committed.get(i, 0),
                    "未成交订量": day.unmet[i], "下轮到手谷物kg": day.spare_kg if i == BAKE else "",
                    "期末各炉余次": " ".join(map(str, day.lives)) if i == BAKE else "",
                    "在途炉": day.in_transit if i == BAKE else "",
                    "重估差": day.revaluation if i == BAKE else "",
                    "本期全社会准入": "是" if day.admitted else "否",
                }
                previous[i] = a.advance


def records(paths):
    data = list(rows(paths))
    output = StringIO(newline="")
    writer = csv.DictWriter(output, fieldnames=list(data[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(data)
    # Exact, dated evidence for all buyers, rejected bids, arrears and transfers.
    ledger = "".join(json.dumps({"scenario": label, **asdict(day)}, ensure_ascii=False,
                                default=str, sort_keys=True)+"\n"
                     for label, days in paths.items() for day in days)
    return {"生产与实现.csv": output.getvalue().encode("utf-8-sig"),
            "订单与支付.jsonl": ledger.encode("utf8")}


def compare(path, expected):
    actual = path.read_bytes().splitlines(keepends=True)
    lines = expected.splitlines(keepends=True)
    require(len(actual) == len(lines), f"{path.name} 记录数不同")
    for line, (a, b) in enumerate(zip(actual, lines), 1):
        require(a == b, f"{path.name} 第 {line} 行与精确复算不同")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="更新三部门记录，不改写历史基准")
    args = parser.parse_args()
    paths = simulate()
    for label, path in paths.items():
        print(label, "→".join(str(d.total("advance")) for d in path),
              "｜逐期总价、总利润偏差", " ".join(f"({a},{b})" for a, b in
                                         (d.residuals for d in path)))
    for label in ("轮替", "留存扩产"):
        require(all(day.admitted for day in paths[label]), label+"未通过准入检验")
    require(paths["买主撤单"][0].books[BAKE].sold == 5, "撤单未留下存货")
    require(paths["赊购到期"][1].defaults == [BAKE], "信用断裂未发生")
    require(not paths["订单换价"][0].admitted, "错误接纳了未守恒的价格")
    for name, content in records(paths).items():
        path = Path(__file__).with_name(name)
        if args.record:
            path.write_bytes(content)
        compare(path, content)
    print(f"三部门 {sum(map(len, paths.values()))*3} 条逐部门记录及订单支付流水一致。")
    x, ra, rb, _, _ = service_step(F(1, 3), F(0))
    first = ra-rb
    gaps = []
    for alternative in (False, True):
        _, ra, rb, _, _ = service_step(x, F(0), alternative)
        gaps.append(ra-rb)
    require(gaps[0] < first < gaps[1], "两种需求反应未分离")
    print(f"相同首期差 {first}、相同新份额 {x}，两种订单下的次期差 {gaps[0]}、{gaps[1]}。")
    for beta in (F(0), F(1, 20), F(1, 3)):
        x = F(1, 3)
        for _ in range(9):
            x, ra, rb, p, r = service_step(x, beta)
        print(f"服务订单 β={beta}，第9次结算 r=({float(ra):.8f},{float(rb):.8f})，"
              f"单价=({float(p):.8f},{float(r):.8f})")
    with localcontext() as ctx:
        ctx.prec = 85
        old, _ = benchmark.replay(benchmark.equal_profit_point())
        benchmark.compare(old)
        print(f"历史标量基准 {len(old)} 行逐字段一致。")


if __name__ == "__main__":
    main()
