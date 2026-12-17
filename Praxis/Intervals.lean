import Praxis.Renewal
import Mathlib.Algebra.BigOperators.Intervals

/- A time account with a finite carry limit. This is a specified social rule
   or a proposed observation test; it is not a physiological law. `load` is
   daily overrun and can be negative. -/
noncomputable section
namespace Praxis.Intervals
open Finset

def carry (initial cap : ℝ) (load : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | n+1 => min cap (carry initial cap load n - load n)

def credit (initial cap : ℝ) (k : ℕ) := if k = 0 then initial else cap

theorem bound_iff (d D : ℝ) (l : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    z ≤ carry d D l n ↔
      ∀ k ≤ n, z + ∑ t ∈ Ico k n, l t ≤ credit d D k := by
  induction n generalizing z with
  | zero => simp [carry,credit]
  | succ n ih =>
    rw [carry,le_min_iff,le_sub_iff_add_le,ih]
    constructor
    · rintro ⟨h,h'⟩ k hk
      rcases Nat.eq_or_lt_of_le hk with rfl|hlt
      · simpa [credit] using h
      · have hn : k ≤ n := Nat.le_of_lt_succ hlt
        rw [sum_Ico_succ_top hn]
        linarith [h' k hn]
    · intro h
      refine ⟨by simpa [credit] using h (n+1) le_rfl,fun k hk => ?_⟩
      have hh := h k (Nat.le_succ_of_le hk)
      rw [sum_Ico_succ_top hk] at hh
      linarith

theorem all_intervals (d D : ℝ) (l : ℕ → ℝ) :
    (∀ n, 0 ≤ carry d D l n) ↔
      ∀ n, ∀ k ≤ n, (∑ t ∈ Ico k n, l t) ≤ credit d D k := by
  simp_rw [bound_iff,zero_add]

-- A surplus target s is compatible with the limited time account exactly
-- when *every* interval has enough time, even if the wage is paid in full.
def load (n b r : ℕ → ℝ) (s : ℝ) (t : ℕ) := n t + s + b t + r t - 24

theorem surplus_window (d D : ℝ) (n b r : ℕ → ℝ) (s : ℝ) :
    (∀ t, 0 ≤ carry d D (load n b r s) t) ↔
      ∀ t, ∀ k ≤ t, ((t-k : ℕ) : ℝ)*s ≤ credit d D k +
        ∑ i ∈ Ico k t, (24-b i-r i-n i) := by
  rw [all_intervals]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  have e (i : ℕ) : load n b r s i = s-(24-b i-r i-n i) := by unfold load; ring
  simp_rw [e,sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul]
  constructor <;> intro <;> linarith

-- Constraint at each date: money on hand, material stock and the recovery
-- account must survive together. Demand for inputs is indexed by NEXT use.
def lives (cash stock energy : ℕ → ℝ) :=
  ∀ n, 0 ≤ cash n ∧ 0 ≤ stock n ∧ 0 ≤ energy n

theorem balance (x a : ℕ → ℝ) (step : ∀ t, x (t+1) = x t-a t) (n : ℕ) :
    x n = x 0 - ∑ i ∈ range n, a i := by
  induction n with
  | zero => simp
  | succ n ih => rw [step,ih,sum_range_succ]; ring

theorem simultaneous {cash stock deficit useNext : ℕ → ℝ}
    (hc : ∀ t, cash (t+1) = cash t-deficit t)
    (hu : ∀ t, stock (t+1) = stock t-useNext t)
    (d D : ℝ) (l : ℕ → ℝ) :
    lives cash stock (carry d D l) ↔
      (∀ n, (∑ t ∈ range n, deficit t) ≤ cash 0) ∧
      (∀ n, (∑ t ∈ range n, useNext t) ≤ stock 0) ∧
      ∀ n, ∀ k ≤ n, (∑ t ∈ Ico k n, l t) ≤ credit d D k := by
  rw [← all_intervals]
  have ec (n : ℕ) : 0 ≤ cash n ↔ (∑ t ∈ range n, deficit t) ≤ cash 0 := by
    rw [balance _ _ hc n,sub_nonneg]
  have es (n : ℕ) : 0 ≤ stock n ↔ (∑ t ∈ range n, useNext t) ≤ stock 0 := by
    rw [balance _ _ hu n,sub_nonneg]
  simp only [lives,ec,es,forall_and]

theorem lost_rest :
    let l : ℕ → ℝ := fun n => if n = 0 then -4 else 2
    (∑ i ∈ range 2, l i) ≤ 0 ∧ carry 0 1 l 1 = 1 ∧ carry 0 1 l 2 = -1 := by
  norm_num [sum_range_succ,carry,min_def]

end Praxis.Intervals
