import Praxis.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Order.MonotoneConvergence

open Filter
open scoped BigOperators Topology

namespace Praxis.Tail

def Enough (x s : ℕ → ℝ) (q : ℝ) :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, k ≤ n ∧ q - ε ≤ x k + ∑ j ∈ Finset.Ico k n, s j

theorem exact_iff {x s f : ℕ → ℝ} {q : ℝ}
    (hs : ∀ n, 0 ≤ s n) (hb : ∀ n, x n ≤ q)
    (hf : ∀ n, (q - x n) / 2 ≤ f n - x n ∧ f n ≤ q)
    (step : ∀ n, x (n + 1) = min (f n) (x n + s n)) :
    Tendsto x atTop (𝓝 q) ↔ Enough x s q := by
  have hmono : Monotone x := monotone_nat_of_le_succ fun n => by
    rw [step, le_min_iff]
    constructor
    · linarith [hb n, (hf n).1]
    · linarith [hs n]
  constructor
  · intro hlim k ε hε
    have hcum (n : ℕ) (hkn : k ≤ n) :
        x n ≤ x k + ∑ j ∈ Finset.Ico k n, s j := by
      induction n, hkn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [step, Finset.sum_Ico_succ_top hn]
        exact (min_le_right _ _).trans (by simpa [add_assoc] using add_le_add_right ih (s n))
    have hevent := (tendsto_order.1 hlim).1 (q - ε) (sub_lt_self q hε)
    obtain ⟨n, hn, hnear⟩ := ((eventually_ge_atTop k).and hevent).exists
    exact ⟨n, hn, hnear.le.trans (hcum n hn)⟩
  · intro henough
    have hbounded : BddAbove (Set.range x) := ⟨q, Set.forall_mem_range.2 hb⟩
    let L := ⨆ n, x n
    have hxL (n : ℕ) : x n ≤ L := le_ciSup hbounded n
    have hLq : L ≤ q := ciSup_le hb
    have hlim : Tendsto x atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbounded
    have hEq : L = q := by
      by_contra hne
      have hlt : L < q := lt_of_le_of_ne hLq hne
      let δ := (q - L) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr hlt)
      have hevent := (tendsto_order.1 hlim).1 (L - δ) (sub_lt_self L hδ)
      obtain ⟨k, hk⟩ := eventually_atTop.1 hevent
      have huse (n : ℕ) (hn : k ≤ n) : x (n + 1) = x n + s n := by
        have hsmall : x (n + 1) - x n < δ := by
          linarith [hxL (n + 1), hk n hn]
        have hthreshold : δ ≤ f n - x n := by
          dsimp [δ]
          linarith [hxL n, (hf n).1]
        have hstrict : x (n + 1) < f n := by linarith
        rcases le_total (x n + s n) (f n) with hle | hle
        · rw [step, min_eq_right hle]
        · exact (hstrict.ne (by rw [step, min_eq_left hle])).elim
      have hcum (n : ℕ) (hkn : k ≤ n) :
          x n = x k + ∑ j ∈ Finset.Ico k n, s j := by
        induction n, hkn using Nat.le_induction with
        | base => simp
        | succ n hn ih => rw [huse n hn, Finset.sum_Ico_succ_top hn, ih, add_assoc]
      obtain ⟨n, hn, hnear⟩ := henough k δ hδ
      rw [← hcum n hn] at hnear
      dsimp [δ] at hnear
      linarith [hxL n]
    rwa [hEq] at hlim

theorem enough_of_unbounded_tail_sums {x s : ℕ → ℝ} {q : ℝ}
    (hunbounded : ∀ (k : ℕ) (B : ℝ),
      ∃ n : ℕ, k ≤ n ∧ B < ∑ j ∈ Finset.Ico k n, s j) :
    Enough x s q := by
  intro k ε _
  obtain ⟨n, hn, hsum⟩ := hunbounded k (q - ε - x k)
  exact ⟨n, hn, by linarith⟩

theorem tendsto_of_unbounded_tail_sums {x s f : ℕ → ℝ} {q : ℝ}
    (hs : ∀ n, 0 ≤ s n) (hb : ∀ n, x n ≤ q)
    (hf : ∀ n, (q - x n) / 2 ≤ f n - x n ∧ f n ≤ q)
    (step : ∀ n, x (n + 1) = min (f n) (x n + s n))
    (hunbounded : ∀ (k : ℕ) (B : ℝ),
      ∃ n : ℕ, k ≤ n ∧ B < ∑ j ∈ Finset.Ico k n, s j) :
    Tendsto x atTop (𝓝 q) :=
  (exact_iff hs hb hf step).2 (enough_of_unbounded_tail_sums hunbounded)

theorem first_period_counterexample :
    ∃ x s : ℕ → ℝ,
      x 0 = 0 ∧ s 0 = 2 ∧
      (∀ n, s (n + 1) = 0) ∧
      (∀ n, 0 ≤ s n) ∧
      (∀ n, x n ≤ 1) ∧
      (∀ n, (1 - x n) / 2 ≤ (x n + 1) / 2 - x n ∧ (x n + 1) / 2 ≤ 1) ∧
      (∀ n, x (n + 1) = min ((x n + 1) / 2) (x n + s n)) ∧
      (∀ n, ∑ j ∈ Finset.Ico 0 (n + 1), s j = 2) ∧
      (∀ n, x (n + 1) = 1 / 2) ∧
      ¬ Tendsto x atTop (𝓝 1) := by
  let x : ℕ → ℝ := fun n => if n = 0 then 0 else 1 / 2
  let s : ℕ → ℝ := fun n => if n = 0 then 2 else 0
  have hx0 : x 0 = 0 := by simp [x]
  have hs0 : s 0 = 2 := by simp [s]
  have hxSucc (n : ℕ) : x (n + 1) = 1 / 2 := by simp [x]
  have hsSucc (n : ℕ) : s (n + 1) = 0 := by simp [s]
  have hsNonneg (n : ℕ) : 0 ≤ s n := by
    cases n with
    | zero => rw [hs0]; norm_num
    | succ n => rw [hsSucc]
  have hxBound (n : ℕ) : x n ≤ 1 := by
    cases n with
    | zero => rw [hx0]; norm_num
    | succ n => rw [hxSucc]; norm_num
  have hfBound (n : ℕ) :
      (1 - x n) / 2 ≤ (x n + 1) / 2 - x n ∧ (x n + 1) / 2 ≤ 1 := by
    constructor <;> linarith [hxBound n]
  have hstep (n : ℕ) : x (n + 1) = min ((x n + 1) / 2) (x n + s n) := by
    rw [hxSucc]
    cases n with
    | zero => rw [hx0, hs0, min_eq_left (by norm_num)]; norm_num
    | succ n => rw [hxSucc, hsSucc, min_eq_right (by norm_num)]; norm_num
  have hsum (n : ℕ) : ∑ j ∈ Finset.Ico 0 (n + 1), s j = 2 := by
    induction n with
    | zero => rw [Finset.sum_Ico_succ_top (Nat.le_refl 0)]; simp [hs0]
    | succ n ih => rw [Finset.sum_Ico_succ_top (Nat.zero_le _), ih, hsSucc, add_zero]
  refine ⟨x, s, hx0, hs0, hsSucc, hsNonneg, hxBound, hfBound, hstep, hsum, hxSucc, ?_⟩
  intro hlim
  have hbound : ∀ᶠ n in atTop, x n ≤ (1 / 2 : ℝ) :=
    (eventually_ge_atTop 1).mono fun n hn => by
      cases n with
      | zero => omega
      | succ n => rw [hxSucc]
  have h := le_of_tendsto hlim hbound
  norm_num at h

end Praxis.Tail
