import Praxis.Turn
import Praxis.Living

/- Compare two ways of delivering exactly the same order over one useful life.
   Incremental maintenance and fuel are charged to the new method. The labour
   and pay displaced are net of any operators common to both methods. -/
noncomputable section
namespace Praxis.Machinery

structure Labour where
  hours : ℝ

structure Cash where
  amount : ℝ

def express (unit : ℝ) (x : Labour) : Cash := ⟨unit * x.hours⟩

structure Job where
  runs : ℕ
  pieces : ℕ
  positive : 0 < runs
  productive : 0 < pieces
  removed : Living.Shift
  build : Labour
  upkeep : Labour
  purchase : Cash
  service : Cash
  wage : Cash
  unit : ℝ
  rate : 0 < unit
  physical : 0 ≤ build.hours ∧ 0 ≤ upkeep.hours
  payments : 0 ≤ purchase.amount ∧ 0 ≤ service.amount ∧ 0 < wage.amount

def Job.output (j : Job) : ℝ := (j.runs : ℝ) * j.pieces
def Job.embodied (j : Job) : Labour := ⟨j.build.hours + j.runs*j.upkeep.hours⟩
def Job.displacedWork (j : Job) : Labour := ⟨j.runs * Living.fresh j.removed⟩
def Job.displacedNeed (j : Job) : Labour := ⟨j.runs * j.removed.need⟩
def Job.bill (j : Job) : Cash := ⟨j.purchase.amount + j.runs*j.service.amount⟩
def Job.payroll (j : Job) : Cash := ⟨j.runs*j.wage.amount⟩
def Job.savesLabour (j : Job) :=
  j.embodied.hours / j.output < j.displacedWork.hours / j.output
def Job.cutsOutlay (j : Job) :=
  j.bill.amount / j.output < j.payroll.amount / j.output
def Job.SettlesAtValue (j : Job) :=
  j.bill = express j.unit j.embodied ∧ j.payroll = express j.unit j.displacedNeed

theorem output_pos (j : Job) : 0 < j.output :=
  mul_pos (Nat.cast_pos.mpr j.positive) (Nat.cast_pos.mpr j.productive)

theorem saving_iff (j : Job) :
    j.savesLabour ↔ j.embodied.hours < j.displacedWork.hours :=
  div_lt_div_iff_of_pos_right (output_pos j)

theorem quote_iff (j : Job) : j.cutsOutlay ↔
    j.purchase.amount < j.runs * (j.wage.amount - j.service.amount) := by
  rw [Job.cutsOutlay, div_lt_div_iff_of_pos_right (output_pos j)]
  unfold Job.bill Job.payroll
  simp only [mul_sub, lt_sub_iff_add_lt]

theorem outlay_at_value (j : Job) (h : j.SettlesAtValue) :
    j.cutsOutlay ↔ j.embodied.hours < j.displacedNeed.hours := by
  rw [Job.cutsOutlay, div_lt_div_iff_of_pos_right (output_pos j), h.1, h.2]
  exact mul_lt_mul_iff_right₀ j.rate

-- The width of the interval is precisely the unpaid part of the displaced
-- work over the useful life. No implication about prices off value is used.
theorem window (j : Job) (h : 0 < Living.surplus j.removed) :
    j.displacedWork.hours - j.displacedNeed.hours = j.runs * Living.surplus j.removed ∧
    j.displacedNeed.hours < j.displacedWork.hours := by
  have e : j.displacedWork.hours - j.displacedNeed.hours =
      j.runs * Living.surplus j.removed := (mul_sub _ _ _).symm
  exact ⟨e,sub_pos.mp (e.symm ▸ mul_pos (Nat.cast_pos.mpr j.positive) h :
    0 < j.displacedWork.hours - j.displacedNeed.hours)⟩

-- Life may outlast the orders which can actually be delivered.
theorem stranded {T work delay : ℝ} {n : ℕ} (j : Job)
    (ht : Turn.ExactTurns T work delay n) (hc : 0 < work+delay)
    (short : T < Turn.totalTime work delay j.runs)
    (low : (n : ℝ) * (j.wage.amount - j.service.amount) ≤ j.purchase.amount)
    (high : j.purchase.amount < j.runs * (j.wage.amount - j.service.amount)) :
    n < j.runs ∧ j.cutsOutlay ∧
      n * j.wage.amount ≤ j.purchase.amount + n * j.service.amount := by
  refine ⟨?_, (quote_iff _).mpr high, by rw [mul_sub] at low; linarith⟩
  have lt := lt_of_le_of_lt ht.1 short
  unfold Turn.totalTime at lt
  exact_mod_cast (lt_of_mul_lt_mul_right lt hc.le)

-- Three batches of three units. 24 hours of work displaced, 12 necessary;
-- manufacturing takes 15 hours. Two money units per social hour.
def fixture : Job where
  runs := 3
  pieces := 3
  positive := by decide
  productive := by decide
  removed := ⟨8,1,4,by norm_num,by norm_num,by norm_num⟩
  build := ⟨15⟩
  upkeep := ⟨0⟩
  purchase := ⟨30⟩
  service := ⟨0⟩
  wage := ⟨8⟩
  unit := 2
  rate := by norm_num
  physical := by norm_num
  payments := by norm_num

theorem wage_reversal :
    let dear : Job := { fixture with wage := ⟨11⟩, payments := by norm_num [fixture] }
    fixture.SettlesAtValue ∧ fixture.savesLabour ∧ ¬ fixture.cutsOutlay ∧
    dear.savesLabour ∧ dear.cutsOutlay ∧ ¬ dear.SettlesAtValue := by
  norm_num [Job.SettlesAtValue,express,saving_iff,quote_iff,Job.bill,Job.payroll,
    Job.displacedWork,Job.displacedNeed,Job.embodied,Living.fresh,fixture,Cash.mk.injEq]

end Praxis.Machinery
