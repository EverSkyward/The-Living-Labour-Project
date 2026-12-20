import Praxis.Living
import Mathlib.Tactic.LinearCombination

noncomputable section
open Finset
namespace Praxis.Social
variable {I : Type*} [Fintype I]

/- c = socially necessary labour transferred; n = labour necessary for
   normal reproduction, distinct from wages; l = new social labour, all in money.
   k is money cost USED, not the whole capital advanced. -/
structure Period (I : Type*) where
  c : I → ℝ
  n : I → ℝ
  l : I → ℝ
  k : I → ℝ
  X : I → ℝ

variable (d : Period I)
def W (i : I) := d.c i + d.l i
def M (i : I) := d.l i - d.n i  -- Signed normal balance. See Division.normal_bridge.
def profit (i : I) := d.X i - d.k i
def gap (i : I) := d.k i - (d.c i + d.n i)

-- Simultaneous premises at the normal benchmark. Division.Net tracks wage charges separately.
structure Admitted : Prop where
  price : ∑ i, d.X i = ∑ i, W d i
  profit : ∑ i, Social.profit d i = ∑ i, M d i

omit [Fintype I] in
theorem division (i : I) :
    profit d i = M d i + (d.X i - W d i) - gap d i := by
  unfold profit W M gap; ring

theorem test : Admitted d ↔ (∑ i, d.X i = ∑ i, W d i) ∧ ∑ i, gap d i = 0 := by
  have eq : ∑ i, profit d i =
      (∑ i, M d i) + ((∑ i, d.X i) - ∑ i, W d i) - ∑ i, gap d i := by
    simp_rw [division,sum_sub_distrib,sum_add_distrib,sum_sub_distrib]
  constructor
  · intro h
    exact ⟨h.price,by linarith [h.profit,h.price]⟩
  · rintro ⟨p,c⟩
    exact ⟨p,by linarith⟩

-- An obstruction often missed in moving from aggregate values to invoices.
-- With one input class at a uniform price and wage equal to value, its price
-- has no freedom if it enters the account in strictly positive total quantity.
theorem one_material (h : Admitted d) {u : I → ℝ} {P a : ℝ}
    (hc : ∀ i, d.c i = a*u i) (hk : ∀ i, d.k i = P*u i+d.n i)
    (hu : 0 < ∑ i, u i) : P = a := by
  have hs := ((test d).mp h).2
  have e (i : I) : gap d i = (P-a)*u i := by
    rw [gap,hc,hk]; ring
  simp_rw [e,← mul_sum] at hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hu.ne')

-- Ledger bridge: old lots and unsold current lots must not silently enter
-- different sides of a comparison.
theorem scope {current unsold opening receipts reprice : ℝ}
    (h : receipts = current - unsold + opening + reprice) :
    receipts = current ↔ unsold = opening + reprice := by
  constructor <;> intro <;> linarith

variable {K r : I → ℝ}
def impulse (K r : I → ℝ) (i : I) :=
  ∑ j, K i * K j * (r i - r j)

theorem offset (K r : I → ℝ) : ∑ i, impulse K r i = 0 := by
  have h : (∑ i, impulse K r i) = -(∑ i, impulse K r i) := by
    unfold impulse
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  linarith

theorem after_sales (hK : ∑ i, K i = 1) (hk : d.k = K)
    (hr : ∀ i, profit d i = K i*r i) (i : I) :
    impulse K r i = d.X i - K i * ∑ j, d.X j := by
  have h (j : I) : K i*K j*(r i-r j) = d.X i*K j-K i*d.X j := by
    have a := hr i
    have b := hr j
    rw [profit,hk] at a b
    linear_combination -K j * a + K i * b
  simp_rw [impulse,h,sum_sub_distrib,← mul_sum,hK,mul_one]

theorem plan_total (K r : I → ℝ) (β : ℝ) :
    (∑ i, (d.X i + β*impulse K r i)) = ∑ i, d.X i := by
  rw [sum_add_distrib,← mul_sum,offset,mul_zero,add_zero]

-- No average enters the pairwise rule. A stopped allocation is a different case.
theorem stationary (hd : Admitted d) (hk : d.k = K) (hK : ∑ i, K i = 1)
    (hpos : ∀ i, 0 < K i) (hr : ∀ i, profit d i = K i*r i)
    {β : ℝ} (hb : 0 ≤ β) (hg : 0 < ∑ i, d.X i) :
    (∀ i, (d.X i + β*impulse K r i)/(∑ j, d.X j) = K i) ↔
      ∀ i, r i = ∑ j, M d j := by
  have hs := hd.profit
  unfold profit at hs
  rw [hk,sum_sub_distrib,hK] at hs
  have h i : d.X i - K i = K i*r i := by simpa [profit,hk] using hr i
  have e i : d.X i + β*impulse K r i - K i*(∑ j, d.X j) =
      (1+β)*K i*(r i-∑ j, M d j) := by
    rw [after_sales d hK hk hr,← hs,show d.X i = K i*r i+K i by linarith [h i]]
    ring
  apply forall_congr'
  intro i
  rw [div_eq_iff hg.ne',← sub_eq_zero,e,mul_eq_zero]
  have hp := mul_pos (by linarith : 0 < 1+β) (hpos i)
  simp [hp.ne',sub_eq_zero]

theorem ceiling_block {P U Q k K R : ℝ} (hp : P ≤ U) (hq : 0 ≤ Q)
    (hK : 0 < K) (h : U*Q < k + R*K) : (P*Q-k)/K < R := by
  rw [div_lt_iff₀ hK]
  linarith [mul_le_mul_of_nonneg_right hp hq]

end Praxis.Social
