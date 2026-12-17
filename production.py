"""A dated, closed money ledger with three distinct products (Python ≥3.9).

Experiments, not estimates. No clearing routine reads value, the aggregate
constraints, a target sector share, or an economy-wide rate of profit.
"""
from dataclasses import dataclass, field
from fractions import Fraction as F


FARM, SHOP, BAKE = FIRMS = ("grain", "oven", "bread")
WORKERS, OWNERS, FUND = "workers", "owners", "retained"
UNIT = F(2)  # money units per hour of social simple labour
LIFE = 3     # completed runs per oven; an idle oven does not wear in this case
KG = 2       # kg per batch, not per unit of money advanced


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Process:
    good: str
    batch: int          # kg, machines, or loaves per completed shift
    hours: int
    normal_batch: int   # independent comparable sample, same product quality
    normal_hours: int
    training: F         # per shift, in social hours
    maintenance: F      # daily reproduction, in social hours

    def __post_init__(self):
        require(self.good in FIRMS and all(isinstance(q, int) for q in
                (self.batch, self.hours, self.normal_batch, self.normal_hours))
                and min(self.batch, self.hours, self.normal_batch,
                self.normal_hours) > 0 and min(self.maintenance, self.training) >= 0
                and self.need > 0, "invalid process or standard")

    @property
    def recognised(self):
        return self.batch * F(self.normal_hours, self.normal_batch)

    @property
    def need(self):
        return self.maintenance + self.training


FARMING = Process(FARM, 12, 8, 12, 8, F(1, 2), F(4))
BUILDING = Process(SHOP, 1, 7, 1, 7, F(5, 2), F(7, 2))
BAKING = Process(BAKE, 3, 8, 3, 8, F(1, 2), F(7, 2))


@dataclass(frozen=True)
class Worker:
    name: str
    skill: str
    available: int = 0  # first date following training
    other_hours: int = 4
    rest: int = 8

    def __post_init__(self):
        require(self.skill in FIRMS and min(self.available, self.rest, self.other_hours) >= 0,
                "invalid worker schedule")


@dataclass(frozen=True)
class Offer:
    buyer: str
    units: int
    ceiling: F
    credit: F = F(0)  # one-period supplier credit, agreed before trading

    def __post_init__(self):
        require(isinstance(self.units, int) and self.units >= 0
                and min(self.ceiling, self.credit) >= 0, "negative bid or fractional lot")


@dataclass(frozen=True)
class Lot:
    good: str
    date: int
    units: int
    cost: F      # unit invoice on inputs, unit production cost on output
    value: F     # transferred plus recognised new labour, expressed in money

    def __post_init__(self):
        require(self.good in FIRMS and isinstance(self.units, int) and self.units > 0
                and min(self.cost, self.value) >= 0, "invalid lot")


@dataclass(frozen=True)
class Oven:
    remaining: int
    price: F
    value: F

    def __post_init__(self):
        require(0 < self.remaining <= LIFE and min(self.price, self.value) >= 0, "invalid oven")


@dataclass(frozen=True)
class Debt:
    due: int
    buyer: str
    seller: str
    amount: F


@dataclass
class Account:
    output: int = 0
    hours: int = 0
    payroll: F = F(0)
    necessary: F = F(0)
    living: F = F(0)
    fixed: F = F(0)
    wear: F = F(0)
    inputs: F = F(0)
    transferred: F = F(0)
    sold: int = 0
    invoice: F = F(0)
    old_sales: F = F(0)
    old_cost: F = F(0)
    collected: F = F(0)
    released: F = F(0)  # earlier receivables paid today
    powered: int = 0
    manual: int = 0
    service_pay: F = F(0)

    @property
    def advance(self):
        return self.fixed + self.inputs + self.payroll

    @property
    def cost(self):
        return self.wear + self.inputs + self.payroll

    @property
    def value(self):
        return self.transferred + self.living

    @property
    def surplus(self):
        return self.living - self.necessary

    @property
    def profit(self):
        # Only the cost of THIS batch's sold units is currently realised.
        return self.invoice - (self.cost*self.sold/self.output if self.output else F(0))

    @property
    def rate(self):
        return self.profit/self.advance if self.advance else None


@dataclass
class Period:
    date: int
    books: dict = field(default_factory=lambda: {i: Account() for i in FIRMS})
    prices: dict = field(default_factory=dict)
    hired: dict = field(default_factory=dict)
    transfers: list = field(default_factory=list)
    deliveries: list = field(default_factory=list)
    unmet: dict = field(default_factory=dict)
    committed: dict = field(default_factory=dict)
    orders: dict = field(default_factory=dict)
    defaults: list = field(default_factory=list)
    absent: tuple = ()
    opening: dict = field(default_factory=dict)
    closing: dict = field(default_factory=dict)
    receivables: tuple = ()
    in_transit: int = 0
    planned: dict = field(default_factory=dict)
    dividends: F = F(0)
    retained: F = F(0)
    revaluation: F = F(0)
    spare_kg: int = 0
    lives: tuple = ()

    def total(self, name):
        return sum((getattr(a, name) for a in self.books.values()), F(0))

    @property
    def residuals(self):
        return self.total("invoice")-self.total("value"), self.total("profit")-self.total("surplus")

    @property
    def admitted(self):
        return (self.total("advance") > 0 and self.residuals == (0, 0)
                and all(a.sold == a.output for a in self.books.values()))

    @property
    def production_prices(self):
        """Ex post only. A failed sale or unequal rate has no such label."""
        rates = {a.rate for a in self.books.values()}
        if not self.admitted or None in rates or len(rates) != 1:
            return None
        r = self.total("surplus")/self.total("advance")
        return {i: (a.cost + r*a.advance)/a.output for i, a in self.books.items()}


def tender(stock, offers, cash):
    """Whole-unit auction. Maximise units filled, then the uniform price.
    Feasible price breakpoints include cash/quantity, not just bid ceilings.
    A buyer has at most one order per market. Ties follow arrival order.
    """
    require(len({b.buyer for b in offers}) == len(offers), "duplicate budget")
    candidates = set()
    for bid in offers:
        for q in range(1, min(stock, bid.units)+1):
            candidates.add(min(F(bid.ceiling), F(cash[bid.buyer]+bid.credit)/q))
    best = (0, F(0), [])
    for p in candidates:
        if p <= 0:
            continue
        left, trades = stock, []
        for bid in offers:
            if p > bid.ceiling:
                continue
            q = min(left, bid.units, (cash[bid.buyer]+bid.credit)//p)
            if q:
                trades.append((bid, q))
                left -= q
        if (stock-left, p) > best[:2]:
            best = stock-left, p, trades
    return best[1:]


def take(lots, good, units):
    """Withdraw FIFO only from the requested physical inventory."""
    require(units >= 0 and all(x.good == good for x in lots)
            and sum(x.units for x in lots) >= units, "wrong product or short delivery")
    batches = []
    while units:
        x = lots.pop(0)
        used = min(x.units, units)
        batches.append(Lot(good, x.date, used, x.cost, x.value))
        if used < x.units:
            lots.insert(0, Lot(good, x.date, x.units-used, x.cost, x.value))
        units -= used
    return batches


@dataclass(frozen=True)
class Market:
    wages: tuple = (9, 12, 8)
    grain: tuple = (Offer(WORKERS, 5, F(1)), Offer(OWNERS, 1, F(1)))
    bread: tuple = (Offer(WORKERS, 5, F(8)), Offer(OWNERS, 4, F(8)))
    grain_bid: F = F(1)
    oven_bid: F = F(16)
    supplier_credit: F = F(0)
    retain: F = F(0)
    open_entry: bool = True
    lag: int = 1
    transit: int = 1     # delivery of today's oven purchase, in periods
    horizon: int = LIFE  # orders expected within the decision horizon
    service_hours: int = 0  # operator's additional paid upkeep time per run
    service_pay: F = F(0)
    manual_backup: bool = False  # same output with a second worker instead of an oven
    home_hours: int = 0  # additional care time per unfilled worker bread order
    bakery: Process = BAKING
    workshop: Process = BUILDING
    farm: Process = FARMING

    def __post_init__(self):
        require(all(isinstance(x, int) for x in (self.lag, self.transit, self.horizon,
                self.service_hours, self.home_hours)) and min(self.lag, self.transit) >= 1
                and min(self.horizon, self.service_hours, self.service_pay, self.home_hours) >= 0
                and 0 <= self.retain <= 1 and len(self.wages) == 3
                and min(self.wages) > 0 and self.oven_bid > 0 and self.grain_bid > 0
                and self.supplier_credit >= 0, "invalid contract")
        require(tuple(x.good for x in (self.farm, self.workshop, self.bakery)) == FIRMS,
                "wrong process")
        require(all(x.buyer in (WORKERS, OWNERS) for x in self.grain+self.bread),
                "only household orders permitted here")

    @property
    def adopts(self):
        # Machinery.quote_iff: net of the operator common to both techniques.
        runs = min(LIFE, max(0, self.horizon-(self.transit-1)))
        return self.oven_bid < runs*(self.wages[2]-self.service_pay)


class Economy:
    def __init__(self, expansion=False):
        self.date = 0
        self.workers = [Worker("F1", FARM), Worker("S1", SHOP),
                        *(Worker(f"B{i}", BAKE) for i in range(1, 4))]
        self.cash = {FARM: F(9), SHOP: F(12), BAKE: F(24),
                     WORKERS: F(0), OWNERS: F(33), FUND: F(0)}
        self.grain = [Lot(FARM, -1, 6, F(1), F(4, 3))]
        self.ovens = [Oven(n, F(16), F(14)) for n in (1, 2, 3)]
        self.history = []
        self.initial_rates = {}
        if expansion:
            self.workers.extend([Worker("S2", SHOP), Worker("F2", FARM, 3),
                                 *(Worker(f"B{i}", BAKE, i-3) for i in range(4, 7))])
            self.cash.update({SHOP: F(24), OWNERS: F(300), FUND: F(26)})
            # Opening retained money and a published previous-period bulletin.
            self.initial_rates = {FARM: F(1, 3), SHOP: F(1, 3), BAKE: F(4, 13)}
        self.stock = {i: [] for i in FIRMS}
        self.leave = set()
        self.insolvent = set()
        self.debts = []
        self.transit = []

    def pay(self, day, payer, payee, amount, purpose):
        require(0 <= amount <= self.cash[payer], f"unfunded payment: {purpose}")
        if amount:
            self.cash[payer] -= amount
            self.cash[payee] += amount
            day.transfers.append((payer, payee, amount, purpose))

    def settle_due(self, day):
        self.insolvent.clear()
        pending = []
        for d in self.debts:
            if d.due > self.date:
                pending.append(d)
                continue
            paid = min(d.amount, self.cash[d.buyer])
            self.pay(day, d.buyer, d.seller, paid, "due")
            day.books[d.seller].released += paid
            if paid < d.amount:
                # Unresolved arrears freeze fresh hiring; no fictitious payment.
                pending.append(Debt(d.due, d.buyer, d.seller, d.amount-paid))
                day.defaults.append(d.buyer)
                self.insolvent.add(d.buyer)
        self.debts = pending

    def crew(self, good, date):
        return [w for w in self.workers if w.skill == good and w.available <= date
                and w.name not in self.leave and good not in self.insolvent]

    def produce(self, day, m):
        require(len({w.name for w in self.workers}) == len(self.workers),
                "a person cannot fill two simultaneous shifts")
        # Revalue remaining service at the current *comparable* labour standard.
        # Original invoice, gross advance and money depreciation stay separate.
        now = UNIT*F(m.workshop.normal_hours, m.workshop.normal_batch)
        for o in self.ovens:
            day.revaluation += (now-o.value)*o.remaining/LIFE
        self.ovens = [Oven(o.remaining, o.price, now) for o in self.ovens]
        for tech, wage in zip((m.farm, m.workshop, m.bakery), m.wages):
            firm = tech.good
            a = day.books[firm]
            crew = self.crew(firm, self.date)
            count = min(len(crew), self.cash[firm]//wage)
            runs = count
            if firm == BAKE:
                capacity = sum(x.units for x in self.grain)//KG
                a.powered = min(capacity, len(self.ovens), len(crew),
                                self.cash[firm]//(wage+m.service_pay))
                a.service_pay = a.powered*m.service_pay
                if m.manual_backup:
                    free = self.cash[firm]-a.powered*wage-a.service_pay
                    a.manual = min(capacity-a.powered, (len(crew)-a.powered)//2,
                                   free//(2*wage))
                count = a.powered+2*a.manual
                runs = a.powered+a.manual
            day.hired[firm] = tuple(w.name for w in crew[:count])
            if not count:
                continue
            a.payroll = F(count*wage)+a.service_pay
            self.pay(day, firm, WORKERS, a.payroll, "wages")
            extra = m.service_hours*a.powered
            a.hours = count*tech.hours+extra
            a.necessary = UNIT*count*tech.need
            # Same-quality manual output faces the same standard. Upkeep is a
            # separate in-house task, here at the simple-labour standard.
            a.living = UNIT*(runs*tech.recognised+extra)
            a.output = runs*tech.batch
            if firm == BAKE:
                for x in take(self.grain, FARM, KG*runs):
                    a.inputs += x.cost*x.units
                    unit = UNIT*F(m.farm.normal_hours, m.farm.normal_batch)
                    day.revaluation += (unit-x.value)*x.units
                    a.transferred += unit*x.units
                used = self.ovens[:a.powered]
                for oven in used:
                    a.fixed += oven.price
                    a.wear += oven.price/LIFE
                    a.transferred += oven.value/LIFE
                self.ovens = [Oven(o.remaining-1, o.price, o.value)
                              for o in used if o.remaining > 1] + self.ovens[a.powered:]
            self.stock[firm].append(Lot(firm, self.date, a.output,
                                        a.cost/a.output, a.value/a.output))
        self.leave = set()

    def recover(self, day, m):
        requested = sum(b.units for b in m.bread if b.buyer == WORKERS)
        received = sum(q for g, _, who, q, _ in day.deliveries if g == BAKE and who == WORKERS)
        # Optional household protocol: missed orders require home preparation.
        # Neither this order nor a consumption bundle determines the wage.
        care = (requested-received)*m.home_hours
        people = {w.name: w for w in self.workers}
        for tech in (m.farm, m.workshop, m.bakery):
            for index, name in enumerate(day.hired[tech.good]):
                person = people[name]
                extra = m.service_hours if index < day.books[tech.good].powered else 0
                if tech.hours+extra+person.rest+person.other_hours+care > 24:
                    self.leave.add(name)
        day.absent = tuple(sorted(self.leave))

    def subscribe(self, day, m):
        """At most one indivisible additional station per branch before procurement.
        Allocation uses only published observations. The fund cannot use
        today's unrealised surplus or the same coin for a second project.
        """
        if not m.open_entry or not self.cash[FUND]:
            return
        if m.lag <= len(self.history):
            reported = self.history[-m.lag].books
            rates = {i: a.rate for i, a in reported.items()}
        elif m.lag == self.date+1:
            rates = self.initial_rates
        else:
            return
        if any(rates.get(i) is None for i in FIRMS):
            return
        for winner in sorted(FIRMS, key=rates.get, reverse=True):
            slots = len(self.crew(winner, self.date+1))-len(day.hired[winner])
            if slots <= 0 or rates[winner] <= 0:
                continue
            price = F(m.wages[FIRMS.index(winner)])
            if winner == BAKE:
                if not m.adopts:
                    continue
                price += m.oven_bid + KG*m.grain_bid + m.service_pay
            day.planned[winner] = price
            if price <= self.cash[FUND]:
                self.pay(day, FUND, winner, price, "subscription")
                day.committed[winner] = price

    def trade(self, day, good, orders, transit=1):
        lots = self.stock[good]
        day.orders[good] = orders
        p, trades = tender(sum(x.units for x in lots), orders, self.cash)
        day.prices[good] = p
        day.unmet[good] = sum(b.units for b in orders)-sum(q for _, q in trades)
        account = day.books[good]
        for bid, count in trades:
            paid = min(p*count, self.cash[bid.buyer])
            self.pay(day, bid.buyer, good, paid, good)
            account.collected += paid
            if paid < p*count:
                self.debts.append(Debt(self.date+1, bid.buyer, good, p*count-paid))
            for lot in take(lots, good, count):
                q = lot.units
                day.deliveries.append((good, lot.date, bid.buyer, q, p))
                if lot.date == self.date:
                    account.sold += q
                    account.invoice += p*q
                else:
                    account.old_sales += p*q
                    account.old_cost += lot.cost*q
                if bid.buyer == BAKE and good == FARM:
                    self.grain.append(Lot(FARM, lot.date, q, p, lot.value))
                if bid.buyer == BAKE and good == SHOP:
                    for _ in range(q):
                        self.transit.append((self.date+transit, Oven(LIFE, p, lot.value)))

    def step(self, m):
        day = Period(self.date)
        day.opening = self.cash.copy()
        kg = sum(x.units for x in self.grain)
        capacity = sum(x.remaining for x in self.ovens) + LIFE*len(self.transit)
        opening_goods = {i: sum(x.units for x in self.stock[i]) for i in FIRMS}
        self.settle_due(day)
        self.produce(day, m)
        # Dated market order: final consumption, durable equipment, then grain.
        # Order capacity uses qualified crew, not knowledge of a future sale.
        self.trade(day, BAKE, m.bread)
        self.recover(day, m)
        self.subscribe(day, m)
        target = min(day.books[BAKE].powered+day.books[BAKE].manual+int(BAKE in day.committed),
                     len(self.crew(BAKE, self.date+1)))
        new = max(0, target-len(self.ovens)-len(self.transit)) if m.adopts else 0
        self.trade(day, SHOP, (Offer(BAKE, new, m.oven_bid, m.supplier_credit),), m.transit)
        self.ovens.extend(o for t, o in self.transit if t == self.date+1)
        self.transit = [(t, o) for t, o in self.transit if t > self.date+1]
        day.in_transit = len(self.transit)
        ready = min(target, len(self.ovens))
        if m.manual_backup:
            ready += min(target-ready, (len(self.crew(BAKE, self.date+1))-ready)//2)
        order = max(0, KG*ready-sum(x.units for x in self.grain))
        self.trade(day, FARM, (Offer(BAKE, order, m.grain_bid), *m.grain))
        day.lives = tuple(o.remaining for o in self.ovens)
        day.spare_kg = sum(x.units for x in self.grain)
        for firm, a in day.books.items():
            # At most cash-backed earnings. An invoiced receivable cannot be
            # distributed now; principal, replacement and payroll have priority.
            secured = a.payroll + sum(d.amount for d in self.debts if d.buyer == firm)
            cash_profit = max(F(0), min(a.profit+a.old_sales-a.old_cost,
                                       a.collected-a.cost-a.old_cost,
                                       self.cash[firm]-secured))
            retained = m.retain*cash_profit
            self.pay(day, firm, FUND, retained, "retain")
            self.pay(day, firm, OWNERS, cash_profit-retained, "dividend")
            day.retained += retained
            day.dividends += cash_profit-retained
            drawn = sum(q for item, _, _, q, _ in day.deliveries if item == firm)
            require(opening_goods[firm]+a.output == drawn+sum(x.units for x in self.stock[firm]),
                    "physical stock ledger")
            issued = sum(d.amount for d in self.debts if d.seller == firm and d.due == self.date+1)
            require(a.invoice+a.old_sales == a.collected+issued, "invoice ledger")
        bakery = day.books[BAKE]
        for item, opening, use, closing in (
            (FARM, kg, KG*(bakery.powered+bakery.manual), day.spare_kg),
            (SHOP, capacity, bakery.powered, sum(day.lives)+LIFE*day.in_transit)
        ):
            incoming = sum(q for g, _, buyer, q, _ in day.deliveries if g == item and buyer == BAKE)
            require(opening+incoming*(LIFE if item == SHOP else 1) == use+closing,
                    "input or service-life balance")
        day.closing = self.cash.copy()
        day.receivables = tuple(self.debts)
        require(sum(self.cash.values()) == sum(day.opening.values()) and min(self.cash.values()) >= 0,
                "cash ledger")
        self.date += 1
        self.history.append(day)
        return day
