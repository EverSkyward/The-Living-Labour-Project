import unittest
from dataclasses import replace
from fractions import Fraction as F

from production import (BAKE, FARM, SHOP, FIRMS, FUND, OWNERS, WORKERS,
                        Economy, Market, Offer, Worker, take, tender)
from replay import expansion, service_step, simulate


class Reproduction(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.paths = simulate()

    def test_recurring_age_and_money_structure(self):
        for d in self.paths["轮替"]:
            self.assertEqual(d.opening, d.closing)
            self.assertEqual((d.lives, d.spare_kg), ((1, 2, 3), 6))
            self.assertEqual(d.production_prices, {FARM: 1, SHOP: 16, BAKE: 8})
            self.assertEqual([d.total(k) for k in ("advance", "cost", "invoice", "surplus")],
                             [99, 67, 100, 33])
            self.assertEqual([d.books[i].surplus for i in FIRMS], [7, 2, 24])
            self.assertEqual([d.books[i].profit for i in FIRMS], [3, 4, 26])

    def test_account_by_account_no_future_money(self):
        for path in self.paths.values():
            for d in path:
                cash = d.opening.copy()
                for payer, payee, amount, _ in d.transfers:
                    self.assertGreaterEqual(cash[payer], amount)
                    cash[payer] -= amount
                    cash[payee] += amount
                self.assertEqual(cash, d.closing)
                for good, date, buyer, q, p in d.deliveries:
                    self.assertLessEqual(date, d.date)
                    bid, = [o for o in d.orders[good] if o.buyer == buyer]
                    self.assertLessEqual(p, bid.ceiling)
                    self.assertGreater(q, 0)
            for a, b in zip(path, path[1:]):
                self.assertEqual(a.closing, b.opening)
                self.assertLessEqual(b.books[BAKE].powered, len(a.lives))
                self.assertLessEqual(2*(b.books[BAKE].output//3), a.spare_kg)

    def test_new_scale_requires_real_inputs(self):
        path = self.paths["留存扩产"]
        self.assertEqual([d.total("advance") for d in path], [111, 137, 163, 198, 198, 198])
        self.assertTrue(all(d.admitted for d in path))
        self.assertIsNone(path[0].production_prices)  # both totals, unequal rates
        self.assertEqual(path[3].production_prices, self.paths["轮替"][0].prices)
        self.assertEqual([d.spare_kg for d in path[:3]], [8, 10, 12])
        self.assertEqual(path[0].closing[FUND], 35)
        self.assertEqual(path[2].committed, {FARM: 9, BAKE: 26})
        self.assertEqual(self.paths["禁止新进入"][0].books[SHOP].sold, 1)
        self.assertFalse(self.paths["公报迟一期"][0].committed)
        self.assertEqual(self.paths["公报迟一期"][1].books[BAKE].output, 9)

    def test_profit_ranking_matters_when_funds_are_scarce(self):
        def choose(farm, bread):
            e = Economy(True)
            e.workers.append(Worker("F3", FARM, 1))
            e.initial_rates.update({FARM: F(farm), BAKE: F(bread)})
            return e.step(expansion()[0])
        self.assertEqual(choose(1, 2).committed, {BAKE: 26})
        d = choose(2, 1)
        self.assertEqual(d.committed, {FARM: 9})
        self.assertEqual(d.planned[BAKE], 26)

    def test_sale_does_not_create_another_shift(self):
        now, later = self.paths["买主撤单"]
        self.assertEqual(now.total("surplus"), 33)
        self.assertEqual(now.books[BAKE].sold, 5)
        self.assertEqual(later.books[BAKE].old_sales, 4*later.prices[BAKE])
        self.assertEqual(later.books[BAKE].old_cost, F(4*46, 9))
        self.assertEqual(later.books[BAKE].living, 32)
        self.assertFalse(now.admitted)

    def test_credit_and_default(self):
        first, second = self.paths["赊购到期"]
        self.assertEqual((first.books[SHOP].invoice, first.books[SHOP].collected), (16, 0))
        self.assertEqual(first.receivables[0].amount, 16)
        self.assertEqual(second.defaults, [BAKE])
        self.assertFalse(second.admitted)  # two zero residuals at a standstill
        self.assertEqual(second.books[BAKE].old_sales, 72)
        e = Economy()
        e.step(Market(bread=(), supplier_credit=F(16)))
        d = e.step(Market())
        paid = e.step(Market())
        self.assertEqual((d.books[SHOP].released, paid.books[SHOP].released), (0, 16))
        self.assertFalse(paid.receivables)

    def test_input_invoice_and_revaluation_do_not_rewrite_the_past(self):
        first, second = self.paths["采购涨价"]
        self.assertEqual((first.books[BAKE].inputs, second.books[BAKE].inputs), (6, 12))
        self.assertEqual(first.books[BAKE].transferred, second.books[BAKE].transferred)
        d = self.paths["无形损耗"][0]
        self.assertEqual((d.books[BAKE].wear, d.books[BAKE].transferred, d.revaluation),
                         (16, 18, -8))
        self.assertEqual(d.residuals, (8, 4))

    def test_same_product_different_private_hours(self):
        base = self.paths["轮替"][0].books[BAKE]
        d, later = self.paths["休息不足"]
        self.assertGreater(d.books[BAKE].hours, base.hours)
        self.assertEqual((d.books[BAKE].living, d.books[BAKE].output), (base.living, base.output))
        self.assertEqual(len(d.absent), 3)
        self.assertFalse(later.hired[BAKE])
        m = Market()
        changed = Economy().step(replace(m, bakery=replace(m.bakery, normal_hours=6)))
        self.assertEqual(changed.books[BAKE].living, 36)
        self.assertEqual(changed.prices, self.paths["轮替"][0].prices)

    def test_wage_demand_and_recovery_are_distinct(self):
        a = self.paths["工资偏离"][0].books[FARM]
        self.assertEqual((a.payroll, a.necessary, a.surplus), (8, 9, 7))
        request = (Offer(WORKERS, 6, F(8)), Offer(OWNERS, 4, F(8)))
        d = Economy().step(Market(bread=request))
        care = self.paths["照料挤占"][0]
        self.assertEqual(d.total("payroll"), care.total("payroll"))
        self.assertFalse(d.absent)
        self.assertIn("F1", care.absent)

    def test_technique_shortage_and_supply_dates(self):
        self.assertTrue(Market().adopts)
        self.assertFalse(Market(horizon=2).adopts)
        self.assertFalse(Market(service_pay=F(3)).adopts)
        self.assertEqual(self.paths["短单改手工"][2].books[BAKE].manual, 1)
        self.assertEqual(self.paths["有偿保养"][0].books[BAKE].service_pay, 6)
        first, second, _ = self.paths["设备在途"]
        self.assertEqual((first.in_transit, second.books[BAKE].output), (1, 6))
        self.assertEqual(self.paths["谷物歉收"][1].books[BAKE].output, 6)
        with self.assertRaises(ValueError):
            take(Economy().grain, SHOP, 1)

    def test_duplicate_use_of_worker_or_wallet_rejected(self):
        e = Economy()
        e.workers.append(Worker("F1", SHOP))
        with self.assertRaises(ValueError):
            e.step(Market())
        bid = Offer(OWNERS, 2, F(8))
        with self.assertRaises(ValueError):
            tender(4, (bid, bid), {OWNERS: F(10)})
        self.assertEqual(tender(2, (bid,), {OWNERS: F(9)}), (F(9, 2), [(bid, 2)]))

    def test_two_funded_orders_reverse_the_comparison(self):
        x = F(1, 3)
        first = service_step(x, F(0))
        self.assertEqual(first, service_step(x, F(0), True))
        y, a, b, _, _ = first
        self.assertEqual((y, a-b), (F(9, 20), F(7, 8)))
        for other, expected in [(False, F(49, 198)), (True, F(707, 594))]:
            _, r, s, _, _ = service_step(y, F(0), other)
            self.assertEqual(r-s, expected)
        for beta in [F(0), F(1, 20), F(1, 3)]:
            self.assertEqual(service_step(F(1, 2), beta),
                             (F(1, 2), F(3, 4), F(3, 4), F(7, 8), F(7, 12)))
