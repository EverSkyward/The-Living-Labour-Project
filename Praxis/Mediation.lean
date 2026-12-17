import Praxis.Social

/- Arithmetic checks for the letters of 30 April and 11 July 1868.
   Differences of rates are observable ex post. No rule for choosing
   an investment, a price, or an order is derived from these identities. -/
noncomputable section
namespace Praxis.Mediation
open Finset

variable {I : Type*} [Fintype I] (d : Social.Period I) (K r : I → ℝ)

-- Without normalizing advances, the pairwise expression measures how far
-- this branch is from receiving a share proportional to its advance.
theorem residual (h : Social.Admitted d)
    (hr : ∀ i, Social.profit d i = K i * r i) (i : I) :
    Social.impulse K r i =
      (∑ j, K j) * Social.profit d i - K i * (∑ j, Social.M d j) := by
  have step (j : I) : K i * K j * (r i - r j) =
      K j * Social.profit d i - K i * Social.profit d j := by
    rw [hr i, hr j]
    ring
  simp_rw [Social.impulse, step, sum_sub_distrib, ← sum_mul, ← mul_sum, h.profit]

-- This is equivalence of closing accounts, not a convergence theorem.
theorem proportional_iff (h : Social.Admitted d)
    (hr : ∀ i, Social.profit d i = K i * r i) (hK : 0 < ∑ j, K j) (i : I) :
    Social.impulse K r i = 0 ↔
      d.X i = d.k i + K i * (∑ j, Social.M d j) / (∑ j, K j) := by
  rw [residual d K r h hr, sub_eq_zero, Social.profit, mul_comm, ← eq_div_iff hK.ne']
  constructor <;> intro <;> linarith

-- Input-price shifts need not vanish in an individual branch.
theorem sign_test (h : Social.Admitted d)
    (hr : ∀ i, Social.profit d i = K i * r i) (hK : 0 < ∑ j, K j) (i : I)
    (hi : Social.impulse K r i = 0) :
    Social.W d i < d.X i ↔
      Social.M d i < Social.gap d i + K i * (∑ j, Social.M d j) / (∑ j, K j) := by
  rw [(proportional_iff d K r h hr hK i).mp hi]
  unfold Social.W Social.M Social.gap
  constructor <;> intro <;> linarith

-- The two aggregate equalities and equal rates need not imply that
-- a branch losing part of its surplus sells below value.
theorem contrary_sign :
    ∃ d : Social.Period Bool, Social.Admitted d ∧
      (∀ i, d.k i ≤ 16 ∧ Social.profit d i / 16 = 1/4) ∧
      Social.profit d true < Social.M d true ∧ Social.W d true < d.X true := by
  let d : Social.Period Bool := ⟨fun _ => 8, fun _ => 4, fun i => if i then 10 else 6,
    fun i => if i then 15 else 9, fun i => if i then 19 else 13⟩
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · constructor <;> rw [Fintype.sum_bool, Fintype.sum_bool] <;>
      norm_num [d, Social.W, Social.M, Social.profit]
  · intro i
    cases i <;> norm_num [d, Social.profit]
  all_goals norm_num [d, Social.M, Social.W, Social.profit]

-- e is the rate for labour actually employed. V counts all uses of the
-- variable advance over the year, not its balance at a single date.
theorem annual {e V K : ℝ} (he : 0 < e) (hk : 0 < K) :
    (e * V / K < e ↔ V < K) ∧ (e * V / K = e ↔ V = K) ∧
    (e < e * V / K ↔ K < V) := by
  rw [div_lt_iff₀ hk, div_eq_iff hk.ne', lt_div_iff₀ hk,
      mul_lt_mul_iff_right₀ he, mul_right_inj' he.ne', mul_lt_mul_iff_right₀ he]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

-- Same service life, same output and other outlays. b is the labour
-- embodied in the new equipment, p its money cost in the common unit.
theorem machine {L N b p w : ℝ} (hl : N < L) :
    (b < L ∧ ¬ b < N ↔ N ≤ b ∧ b < L) ∧
    (p < w ↔ b - N < (w - N) - (p - b)) ∧
    (∃ z : ℝ, N < z ∧ z < L) := by
  refine ⟨by simp [and_comm], ?_, ⟨(N+L)/2, by linarith, by linarith⟩⟩
  constructor <;> intro <;> linarith

-- If part a of the surplus is accumulated, the rest must support B.
-- The minimality statement does not assume a continuous workforce.
theorem threshold {a m B : ℝ} (ha : a < 1) (hm : 0 < m) (n : ℕ) :
    (B ≤ (1-a) * (n*m) ∧ ∀ j : ℕ, j < n → (1-a) * (j*m) < B) ↔
    (B / ((1-a)*m) ≤ (n : ℝ) ∧ ∀ j : ℕ, j < n → (j : ℝ) < B / ((1-a)*m)) := by
  have hp := mul_pos (sub_pos.mpr ha) hm
  simp_rw [div_le_iff₀ hp, lt_div_iff₀ hp, mul_left_comm (1-a)]

theorem eight :
    (16 : ℝ) ≤ (1-1/2) * (8*4) ∧
    ∀ j : ℕ, j < 8 → (1-1/2 : ℝ) * (j*4) < 16 := by
  refine ⟨by norm_num, ?_⟩
  intro j hj
  have h : (j : ℝ) < 8 := by exact_mod_cast hj
  linarith

end Praxis.Mediation
