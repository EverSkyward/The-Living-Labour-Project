import Praxis.Living
import Praxis.Renewal
import Praxis.Parts
import Praxis.Turn
import Praxis.Payments
import Praxis.Measure

/- A private batch and an independently observed normal process of the same
   quality. This is a proposed normalisation, not a theorem of economic history.
   The commodity index prevents adding kg of grain to pieces of bread. -/
noncomputable section
namespace Praxis.Workshop

inductive Good where
  | grain | oven | bread

structure Quantity (g : Good) where
  units : ℕ

structure Batch (g : Good) where
  lot : Quantity g
  time : ℝ
  positive : 0 < time

structure Standard (g : Good) where
  sample : Batch g
  good : 0 < sample.lot.units
  reduction : ℝ
  pos : 0 < reduction

variable {g : Good}

def normal (s : Standard g) : ℝ :=
  s.sample.time * s.reduction / s.sample.lot.units

def observed (s : Standard g) (b : Batch g) {n : ℝ} (hn : 0 < n) :
    Living.Shift where
  time := b.time
  effective := b.lot.units * normal s / b.time
  need := n
  lawful := b.positive.le
  conversion := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (mul_nonneg s.sample.positive.le s.pos.le) (Nat.cast_nonneg _))) b.positive.le
  necessary := hn

theorem normal_hours (s : Standard g) (b : Batch g) {n : ℝ} (hn : 0 < n) :
    Living.fresh (observed s b hn) = b.lot.units * normal s :=
  mul_div_cancel₀ _ b.positive.ne'

-- Holding the normal process and product fixed, doubling private hours alone
-- does not double the labour recognised at that standard.
theorem same_batch (s : Standard g) (a b : Batch g) {n : ℝ} (hn : 0 < n)
    (h : a.lot = b.lot) :
    Living.surplus (observed s a hn) = Living.surplus (observed s b hn) := by
  rw [Living.surplus, Living.surplus, normal_hours, normal_hours, h]
  rfl

theorem normal_change (s t : Standard g) (b : Batch g) {n : ℝ} (hn : 0 < n)
    (hq : 0 < b.lot.units) (h : normal t < normal s) :
    Living.surplus (observed t b hn) < Living.surplus (observed s b hn) := by
  rw [Living.surplus, Living.surplus, normal_hours, normal_hours]
  exact sub_lt_sub_iff_right _ |>.mpr (mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr hq))

-- A delivery for the *new* scale cannot be inferred from cash coverage.
-- The allowable number of runs also depends on qualified time after rest.
def feasible (n : ℕ) (stock : Quantity .grain) (ovens : Quantity .oven)
    (hours overhead rest : ℝ) (qualified : ℕ) :=
  2*n ≤ stock.units ∧ n ≤ ovens.units ∧ n ≤ qualified ∧
  ∃ r : ℝ, 0 ≤ r ∧ rest ≤ r ∧ hours + overhead + r ≤ 24

theorem run_capacity {n : ℕ} {stock : Quantity .grain} {ovens : Quantity .oven}
    {hours overhead rest : ℝ} {qualified : ℕ} (hr : 0 ≤ rest) :
    feasible n stock ovens hours overhead rest qualified ↔
      n ≤ min (stock.units / 2) (min ovens.units qualified) ∧
      hours + overhead + rest ≤ 24 := by
  rw [feasible, Renewal.daily_rest_iff hr, le_min_iff, le_min_iff]
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),Nat.mul_comm n 2]
  simp only [and_assoc]

theorem rollover {n : ℕ} {wear price reserve stock : ℝ}
    (hr : Turn.RecoversTransfer n wear reserve) :
    Turn.CanReplace reserve price stock ↔
      price ≤ (n : ℝ)*wear ∧ 1 ≤ stock := by
  rw [Turn.CanReplace, hr, Turn.transferredValue]

-- Full knowledge of both formations. After releasing principal a lender
-- requires a payment i*K from profit. There is no outside line of credit.
def renews (r : Measure.Return) (i : ℝ) :=
  Payments.CanReplenish (Measure.profit r) (i*r.advanced) 0

theorem renews_iff (r : Measure.Return) (i : ℝ) (hk : 0 < r.advanced) :
    renews r i ↔ i ≤ Measure.yieldRate r := by
  rw [renews, Payments.CanReplenish, Measure.yieldRate, le_div_iff₀ hk]
  simp

theorem transparent_selection :
    ∃ a b : Measure.Formation, ∃ x y : Measure.Return,
      Measure.First a x ∧ Measure.First b y ∧
      Measure.profit x = Measure.surplus a ∧ Measure.profit y = Measure.surplus b ∧
      Measure.surplus a = Measure.surplus b ∧
      Measure.exploitation a < Measure.exploitation b ∧
      ∀ i : ℝ, 1/6 < i → i ≤ 1/4 → renews x i ∧ ¬ renews y i := by
  obtain ⟨a,b,x,y,ha,hb,sa,_,sb,_,_,_,rx,ry,lt,_⟩ := Measure.first_opposition
  refine ⟨a,b,x,y,ha,hb,Measure.same_amount ha,Measure.same_amount hb,sa.trans sb.symm,lt,?_⟩
  intro i lo hi
  rw [renews_iff _ _ (ha.1.trans ha.2.1), renews_iff _ _ (hb.1.trans hb.2.1), rx, ry]
  exact ⟨hi,not_le.mpr lo⟩

-- A real decision margin: one acquisition ties up F but only d is used
-- this period. Subtracting all of F would reject a viable renewal.
theorem misclassified {d F u v X i : ℝ} (hd : 0 < d) (hdF : d < F)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (yes : i * (F+u+v) ≤ X - (d+u+v)) (no : X - (F+u+v) < i*(F+u+v)) :
    renews ⟨d+u+v,F+u+v,X⟩ i ∧ ¬ renews ⟨F+u+v,F+u+v,X⟩ i ∧
      (X-(d+u+v))/(F+u+v) - (X-(F+u+v))/(F+u+v) = (F-d)/(F+u+v) := by
  have h := Parts.cost_price_and_advance (X := X) hd hdF hu hv rfl rfl rfl
  exact ⟨⟨le_rfl, by simpa [Measure.profit] using yes⟩,
    fun h' => no.not_ge (by simpa [Measure.profit] using h'.2),h.2.2.2.2.2⟩

end Praxis.Workshop
