import Praxis.Measure

/- Follow invoices for specified lots actually used up next period.
   Their values transfer without revaluation. This is a two-date test
   on whole offers, not a rule for deriving production from purchases. -/
noncomputable section
namespace Praxis.Carry
open Finset Social

-- Other transfers and other costs exclude the traced lots and wages.
-- The wage charge here equals normal need. bids are next-period totals.
structure Next where
  transfer : ℝ
  cost : ℝ
  labour : ℝ
  need : ℝ
  bids : Set ℝ

def later (n : Next) (value price y : ℝ) : Period Unit :=
  ⟨fun _ => value + n.transfer, fun _ => n.need, fun _ => n.labour,
    fun _ => price + n.cost + n.need, fun _ => y⟩

variable {I : Type*} [Fintype I]

def options (d : Period I) (offers : Set (I → ℝ)) (used : Finset I) (n : Next) :=
  {x ∈ Measure.salesOptions d offers | ∃ y ∈ n.bids,
    Admitted (later n (∑ i ∈ used, W d i) (∑ i ∈ used, x i) y)}

theorem filter (d : Period I) (offers : Set (I → ℝ)) (used : Finset I)
    (n : Next) (x : I → ℝ) :
    x ∈ options d offers used n ↔ x ∈ Measure.salesOptions d offers ∧
      (∑ i ∈ used, x i) + (n.cost - n.transfer) = (∑ i ∈ used, W d i) ∧
      (∑ i ∈ used, W d i) + n.transfer + n.labour ∈ n.bids := by
  refine and_congr_right' ?_
  simp only [test, Fintype.sum_unique, later, W, gap]
  constructor
  · rintro ⟨y, hy, rfl, h⟩
    exact ⟨by linarith, hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨_, hy, rfl, by linarith⟩

-- Includes the empty-screen exception. A common continuation forces
-- equality of the traced totals, not equality lot by lot.
theorem same_or_disjoint {d e : Period I} {offers : Set (I → ℝ)}
    (today : Measure.salesOptions d offers = Measure.salesOptions e offers)
    (used : Finset I) (n : Next) :
    ((∑ i ∈ used, W d i) = ∑ i ∈ used, W e i →
      options d offers used n = options e offers used n) ∧
    ((∑ i ∈ used, W d i) ≠ ∑ i ∈ used, W e i →
      Disjoint (options d offers used n) (options e offers used n)) := by
  constructor
  · intro same
    ext x
    rw [filter, filter, today, same]
  · intro diff
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact diff (((filter _ _ _ _ _).mp hx).2.1.symm.trans ((filter _ _ _ _ _).mp hy).2.1)

-- When the FIRST screen already agrees, tracing both lots can restore
-- agreement lost by tracing just one. The later bid still matters.
theorem all_used (d : Period I) (offers : Set (I → ℝ)) (n : Next) (x : I → ℝ) :
    x ∈ options d offers univ n ↔ x ∈ Measure.salesOptions d offers ∧
      n.cost = n.transfer ∧ (∑ i, W d i) + n.transfer + n.labour ∈ n.bids := by
  rw [filter]
  refine and_congr_right fun h => ?_
  rw [((Measure.sales_test _ _ _).mp h).2.1, add_eq_left, sub_eq_zero]

end Praxis.Carry
