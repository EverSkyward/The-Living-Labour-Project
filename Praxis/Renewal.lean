import Praxis.Basic

namespace Praxis.Renewal

noncomputable section

open Finset

/-! These are consequences of the stated accounting assumptions, not empirical laws. -/

theorem daily_rest_iff {h b r : ℝ} (hr : 0 ≤ r) :
    (∃ t : ℝ, 0 ≤ t ∧ r ≤ t ∧ h + b + t ≤ 24) ↔ h + b + r ≤ 24 := by
  constructor
  · rintro ⟨t, _, hrt, hday⟩
    linarith
  · intro hday
    exact ⟨r, hr, le_rfl, hday⟩

private lemma sum_balance {s flow : ℕ → ℝ}
    (step : ∀ n, s (n + 1) = s n + flow n) (n : ℕ) :
    s n = s 0 + ∑ i ∈ range n, flow i := by
  induction n with
  | zero => simp
  | succ n ih => rw [step, ih, sum_range_succ, add_assoc]

theorem recovery_balance {d h b r : ℕ → ℝ}
    (step : ∀ n, d (n + 1) = d n + 24 - h n - b n - r n) (n : ℕ) :
    d n = d 0 - ∑ i ∈ range n, (h i + b i + r i - 24) := by
  have increment (i : ℕ) : d (i + 1) = d i + -(h i + b i + r i - 24) := by
    rw [step]
    ring
  rw [sum_balance increment n, sum_neg_distrib, sub_eq_add_neg]

theorem recovery_prefix_iff {d h b r : ℕ → ℝ}
    (step : ∀ n, d (n + 1) = d n + 24 - h n - b n - r n) (N : ℕ) :
    (∀ n ≤ N, 0 ≤ d n) ↔
      ∀ n ≤ N, (∑ i ∈ range n, (h i + b i + r i - 24)) ≤ d 0 := by
  constructor
  · intro nonnegative n hn
    exact sub_nonneg.mp ((recovery_balance step n) ▸ nonnegative n hn)
  · intro cumulative n hn
    rw [recovery_balance step n]
    exact sub_nonneg.mpr (cumulative n hn)

theorem eventual_recovery_overdraft {d h b r : ℕ → ℝ} {ε : ℝ}
    (step : ∀ n, d (n + 1) = d n + 24 - h n - b n - r n)
    (hε : 0 < ε) (gap : ∀ n, ε ≤ h n + b n + r n - 24) :
    ∃ n, d n < 0 := by
  have bound (n : ℕ) : (n : ℝ) * ε ≤ ∑ i ∈ range n, (h i + b i + r i - 24) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, sum_range_succ]
      exact add_le_add ih (gap n)
  obtain ⟨n, hn⟩ := exists_nat_gt (d 0 / ε)
  have hlt := (div_lt_iff₀ hε).mp hn
  refine ⟨n, ?_⟩
  rw [recovery_balance step n]
  exact sub_neg.mpr (hlt.trans_le (bound n))

theorem same_pay_hours_different_recovery :
    let payA : ℕ → ℝ := fun _ => 100
    let payB : ℕ → ℝ := fun _ => 100
    let hA : ℕ → ℝ := fun n => if n = 0 then 15 else 5
    let hB : ℕ → ℝ := fun _ => 10
    let b : ℝ := 4
    let r : ℝ := 8
    ∃ dA dB : ℕ → ℝ,
      (∀ n < 2, payA n = payB n ∧ payA n = 100) ∧
      (∑ i ∈ range 2, hA i) = 20 ∧ (∑ i ∈ range 2, hB i) = 20 ∧
      dA 0 = 0 ∧ dB 0 = 0 ∧
      (∀ n < 2, dA (n + 1) = dA n + 24 - hA n - b - r) ∧
      (∀ n < 2, dB (n + 1) = dB n + 24 - hB n - b - r) ∧
      dA 1 = -3 ∧ dB 1 = 2 ∧ dA 2 = 4 ∧ dB 2 = 4 ∧
      dA 1 < 0 ∧ (∀ n ≤ 2, 0 ≤ dB n) := by
  dsimp only
  refine ⟨fun n => ∑ i ∈ range n, (24 - (if i = 0 then 15 else 5) - 4 - 8),
    fun n => ∑ _i ∈ range n, (24 - 10 - 4 - 8), ?_⟩
  refine ⟨fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]
  · simp
  · simp
  · intro n _
    simp only [sum_range_succ]
    ring
  · intro n _
    simp only [sum_range_succ]
    ring
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ]
  · intro n hn
    have days : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases days with rfl | rfl | rfl <;> norm_num [sum_range_succ]

theorem hiring_prefix_iff {stock entrants exits plan : ℕ → ℝ}
    (step : ∀ n, stock (n + 1) = stock n + entrants n - exits n) (N : ℕ) :
    (∀ n ≤ N, plan n ≤ stock n) ↔
      ∀ n ≤ N, plan n ≤ stock 0 + ∑ i ∈ range n, (entrants i - exits i) := by
  have increment (i : ℕ) : stock (i + 1) = stock i + (entrants i - exits i) := by
    rw [step]
    ring
  constructor
  · intro meets n hn
    exact (sum_balance increment n) ▸ meets n hn
  · intro cumulative n hn
    rw [sum_balance increment n]
    exact cumulative n hn

theorem enough_people_missing_skill :
    let available : Bool → ℝ := fun skilled => if skilled then 0 else 5
    let plan : Bool → ℝ := fun skilled => if skilled then 1 else 3
    plan false + plan true ≤ available false + available true ∧
      available true < plan true ∧
      ¬ ∃ hired : Bool → ℝ, ∀ skill, plan skill ≤ hired skill ∧ hired skill ≤ available skill := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨hired, meets⟩
  have impossible := (meets true).1.trans (meets true).2
  norm_num at impossible

end

end Praxis.Renewal
