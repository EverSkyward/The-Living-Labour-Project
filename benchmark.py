#!/usr/bin/env python3
"""b3f6325 的标量基准，仅用于回归。旧 CSV 的“实物”列是统一折算量。"""

import argparse
import csv
from dataclasses import dataclass
from decimal import Decimal, getcontext
from pathlib import Path


D = Decimal
ZERO, ONE = D(0), D(1)
INITIAL_P = D(".4")
PERIODS = 100
TOL = D("1e-80")


@dataclass(frozen=True)
class Production:
    advance: Decimal
    material: Decimal
    necessary: Decimal
    wage: Decimal
    living: Decimal
    output: Decimal
    sales: Decimal

    @property
    def surplus(self):
        return self.living - self.necessary

    @property
    def profit_rate(self):
        return (self.sales - self.advance) / self.advance


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def equal(left, right, label):
    check(abs(left - right) <= TOL, f"{label}：{left} ≠ {right}")


def inputs(p):
    return D(".75") * p, D(".5") * (ONE - p)


def produce(p):
    material_a, material_b = inputs(p)
    necessary_a, necessary_b = D(".25") * p, D(".5") * (ONE - p)
    living_a, living_b = 2 * necessary_a, 2 * necessary_b
    sales_b = D(".4") + (living_a - necessary_a) + (living_b - necessary_b)
    return (
        Production(p, material_a, necessary_a, necessary_a, living_a,
                   material_a + living_a, D(".6")),
        Production(ONE - p, material_b, necessary_b, necessary_b, living_b,
                   material_b + living_b, sales_b),
    )


def equal_profit_point():
    lo, hi = D(".1"), D(".9")

    def gap(p):
        a, b = produce(p)
        return a.profit_rate - b.profit_rate

    check(gap(lo) > 0 > gap(hi), "二分区间未夹住等利点")
    while hi - lo > TOL / 10:
        mid = (lo + hi) / 2
        if gap(mid) > 0:
            lo = mid
        else:
            hi = mid
    point = (lo + hi) / 2
    equal(gap(point), ZERO, "长期等利点")
    return point


def purchase(material, price_a, price_b, output_a, output_b, min_a):
    # P != R 时直接消元。P 和 R 很接近时也不把它们当成相等：
    # 解必须同时通过现货边界与支付残差校验。
    if price_a != price_b:
        a = material * (ONE - price_b) / (price_a - price_b)
    else:
        # 同价仅在单价为 1（或需求为零）时有解；从可行区间取左端。
        check(price_a == ONE or material == ZERO, "同价时采购预算无解")
        a = max(ZERO, material - output_b, min_a)
    b = material - a
    check(min_a - TOL <= a <= output_a + TOL, "甲货现货或专项料不足")
    check(-TOL <= b <= output_b + TOL, "乙货现货不足")
    equal(a + b, material, "下轮共购实物")
    equal(price_a * a + price_b * b, material, "下轮共付货款")
    equal((price_a - ONE) * a + (price_b - ONE) * b, ZERO, "采购价差抵消")
    return a, b


def settle(t, p, material_room, crew_room):
    a, b = produce(p)
    for name, part in (("甲", a), ("乙", b)):
        equal(part.material + part.wage, part.advance, f"{name}预付构成")
        equal(part.output, part.advance + part.surplus, f"{name}产量价值")
    output = a.output + b.output
    sales = a.sales + b.sales
    equal(output, ONE + a.surplus + b.surplus, "社会实物总量")
    equal(sales, output, "社会销售总额")

    switch = D(".05") * p * (ONE - p) * (a.profit_rate - b.profit_rate)
    plan_a, plan_b = a.sales + switch, b.sales - switch
    equal(plan_a + plan_b, sales, "重整前改投零和")
    z0 = plan_a / sales
    equal(z0 + plan_b / sales, ONE, "计划预付总额")
    z = min(z0, p + min(material_room, crew_room))
    check(ZERO < z < ONE, "实际资本份额出界")
    limit = "计划"
    if z < z0:
        if material_room == crew_room:
            limit = "原料和工班"
        elif material_room < crew_room:
            limit = "仅原料"
        else:
            limit = "仅工班"
    transfer_a = z * sales - a.sales
    transfer_b = (ONE - z) * sales - b.sales
    equal(transfer_a + transfer_b, ZERO, "交割后净改投")
    equal(z * sales - plan_a + (ONE - z) * sales - plan_b, ZERO, "限额重分配零和")
    equal((z - p) + ((ONE - z) - b.advance), ZERO, "实际资本份额改投零和")

    special_need, special_supply = z / 4, (p + material_room) / 4
    check(special_need <= special_supply + TOL, "甲专项料扩产额度不足")
    check(special_supply <= a.material + TOL, "专项料可供量超出现有甲原料")
    check(z <= p + crew_room + TOL, "新工班扩产额度不足")
    next_a, next_b = inputs(z)
    material = next_a + next_b
    price_a, price_b = a.sales / a.output, b.sales / b.output
    # 两部门按同一采购配比交割。甲部门分得的甲货中划出专项料，
    # 专项料已计入甲部门原料用量，无须加购。
    share_a = next_a / material
    qty_a, qty_b = purchase(material, price_a, price_b, a.output, b.output,
                            special_need / share_a)
    check(qty_a * share_a >= special_need - TOL, "甲部门采购中专项料不足")
    equal(price_a * a.output, a.sales, "甲全批同价支付")
    equal(price_b * b.output, b.sales, "乙全批同价支付")
    paid = price_a * qty_a + price_b * qty_b
    equal(paid * share_a, next_a, "下轮甲原料款")
    equal(paid * (ONE - share_a), next_b, "下轮乙原料款")
    equal(next_a + z / 4, z, "下轮甲预付覆盖原料与工资")
    equal(next_b + (ONE - z) / 2, ONE - z, "下轮乙预付覆盖原料与工资")
    remaining_a, remaining_b = a.output - qty_a, b.output - qty_b
    final_qty = remaining_a + remaining_b
    final_sales = price_a * remaining_a + price_b * remaining_b
    check(final_qty >= ZERO and final_sales >= ZERO, "社会最终用途出现负数")
    equal(material + final_qty, output, "实物交割总量")
    equal(paid + final_sales, sales, "货币交割总量")
    equal(final_qty, final_sales, "社会最终用途总量与总额")

    return {
        "期(t=0起)": t, "本期甲预付p": p, "本期乙预付": b.advance,
        "甲原料": a.material, "乙原料": b.material,
        "甲必要劳动": a.necessary, "乙必要劳动": b.necessary,
        "甲工资": a.wage, "乙工资": b.wage, "甲活劳动": a.living, "乙活劳动": b.living,
        "甲剩余劳动": a.surplus, "乙剩余劳动": b.surplus,
        "甲产量A": a.output, "乙产量B": b.output, "实物总量": output,
        "甲销售额X": a.sales, "乙销售额Y": b.sales, "销售总额": sales,
        "甲利润率": a.profit_rate, "乙利润率": b.profit_rate,
        "甲单价P": price_a, "乙单价R": price_b,
        "重整前甲改投": switch, "重整前乙改投": -switch,
        "重整前甲计划资本": plan_a, "重整前乙计划资本": plan_b, "计划甲份额z0": z0,
        "原料余地": material_room, "工班余地": crew_room, "实际扩产余地": min(material_room, crew_room),
        "甲专项料需用": special_need, "甲专项料可供": special_supply, "约束": limit,
        "下轮甲实际份额z": z, "下轮乙实际份额": ONE - z,
        "交割后甲改投": transfer_a, "交割后乙改投": transfer_b,
        "下轮甲原料": next_a, "下轮乙原料": next_b, "下轮原料总量C": material,
        "采购甲货a": qty_a, "采购乙货b": qty_b,
        "采购甲货价差": (price_a - ONE) * qty_a, "采购乙货价差": (price_b - ONE) * qty_b,
        "原料采购总额": paid, "社会最终用途总量": final_qty, "社会最终用途销售额": final_sales,
    }


def wide(t):
    return D(".2")


def first(t):
    return D(".2") if t == 0 else ZERO


def slow(t):
    return D(".001")


def none(t):
    return ZERO


def halving(t):
    return D(".005") / 2 ** t


def replay(point):
    # 额外两条路径分别只收紧一种额度。
    cases = (
        ("双常量 .2", wide, wide, point, {}),
        ("双首期 .2", first, first, D(".43"), {"原料和工班": PERIODS - 1}),
        ("双每期 .001", slow, slow, point, {"原料和工班": 30}),
        ("双始终 0", none, none, INITIAL_P, {"原料和工班": PERIODS}),
        ("双逐期减半", halving, halving, D(".41"), {"原料和工班": PERIODS}),
        ("仅工班受限", wide, slow, point, {"仅工班": 30}),
        ("仅原料受限", slow, wide, point, {"仅原料": 30}),
    )
    rows = []
    summary = []
    for name, material_room, crew_room, limit_point, expected_counts in cases:
        p = INITIAL_P
        pending = inputs(p)
        counts = {}
        for t in range(PERIODS):
            try:
                row = settle(t, p, material_room(t), crew_room(t))
                equal(row["甲原料"], pending[0], "上轮交割与本轮甲实际用料")
                equal(row["乙原料"], pending[1], "上轮交割与本轮乙实际用料")
                z = row["下轮甲实际份额z"]
                check(p - TOL <= z <= point + TOL, "实际份额未单调趋向或停在等利点下")
                # 由 p(1-p)(r甲-r乙)=X-p(X+Y) 独立核对份额增量。
                planned_gain = D("1.05") * (row["甲销售额X"] / row["销售总额"] - p)
                equal(z - p, min(planned_gain, material_room(t), crew_room(t)), "实际路径")
            except ArithmeticError as exc:
                raise ArithmeticError(f"{name}，第 {t} 期：{exc}") from exc
            pending = row["下轮甲原料"], row["下轮乙原料"]
            p = z
            if row["约束"] != "计划":
                counts[row["约束"]] = counts.get(row["约束"], 0) + 1
            rows.append({"样本": name, **row})
        check(counts == expected_counts, f"{name}：约束期数 {counts}，预期 {expected_counts}")
        if material_room is halving:
            equal(p, limit_point - D(".01") / 2 ** PERIODS, "减半路径有限期份额")
        else:
            equal(p, limit_point, f"{name}：期末实际份额")
        next_a, next_b = produce(p)
        equal(next_a.material, pending[0], f"{name}：末次交割与下轮甲实际用料")
        equal(next_b.material, pending[1], f"{name}：末次交割与下轮乙实际用料")
        gap = next_a.profit_rate - next_b.profit_rate
        if limit_point == point:
            equal(gap, ZERO, f"{name}：期末利润率差")
        else:
            check(gap > 0, f"{name}：额度截断后仍应有正利润率差")
        summary.append((name, sum(counts.values()), p, limit_point, gap))
    return rows, summary


def compare(rows):
    path = Path(__file__).with_name("交割与改投.csv")
    with path.open(encoding="utf-8-sig", newline="") as file:
        reader = csv.reader(file)
        check(next(reader, None) == list(rows[0]), "基准列名")
        for n, row in enumerate(rows, start=2):
            check(next(reader, None) == list(map(str, row.values())), f"基准第 {n} 行")
        check(next(reader, None) is None, "基准有多余记录")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="写入同目录的交割与改投.csv")
    args = parser.parse_args()
    getcontext().prec = 85
    point = equal_profit_point()
    rows, summary = replay(point)
    common_rate = produce(point)[0].profit_rate
    print(f"等利甲份额 {point:.24f}；共同利润率 {common_rate:.12f}")
    print(f"标量基准每条 {PERIODS} 期；统一折算量、支付及份额校验通过。")
    for name, constrained, p, limit_point, gap in summary:
        shown_gap = ZERO if abs(gap) <= TOL else gap
        print(f"{name}：受限 {constrained:3d} 期，期末甲份额 {p:.12f}，"
              f"长期 {limit_point:.12f}，期末利润率差 {shown_gap:+.12f}")
    if args.record:
        path = Path(__file__).with_name("交割与改投.csv")
        with path.open("w", encoding="utf-8-sig", newline="") as file:
            writer = csv.DictWriter(file, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
        print(f"已记录 {len(rows)} 行：{path}")
    else:
        compare(rows)


if __name__ == "__main__":
    main()
