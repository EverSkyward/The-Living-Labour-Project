import Praxis.Basic

/- Historical scalar benchmark. A, B and C use the same normalised unit as
   value. Common processing and one-for-one conversion are assumptions. The
   old identifiers below do not establish use-value substitutability.
   See Workshop.Quantity and Reproduction.Stock for the typed alternative. -/
namespace Praxis.Material

noncomputable section

def A (p : ℝ) : ℝ := 5 * p / 4
def B (p : ℝ) : ℝ := 3 * (1 - p) / 2
def G (p : ℝ) : ℝ := A p + B p
def X : ℝ := 3 / 5
def Y (p : ℝ) : ℝ := 2 / 5 + p / 4 + (1 - p) / 2
def P (p : ℝ) : ℝ := X / A p
def R (p : ℝ) : ℝ := Y p / B p

def firstNeed (z : ℝ) : ℝ := 3 * z / 4
def secondNeed (z : ℝ) : ℝ := (1 - z) / 2
def C (z : ℝ) : ℝ := firstNeed z + secondNeed z

def a (p z : ℝ) : ℝ := C z * A p / G p
def b (p z : ℝ) : ℝ := C z * B p / G p
def unitCost (p u v : ℝ) : ℝ := (P p * u + R p * v) / (u + v)

def specialNeed (z : ℝ) : ℝ := z / 4
def specialSupply (p s : ℝ) : ℝ := (p + s) / 4

private theorem output_bounds {p : ℝ} (hp₀ : 2 / 5 ≤ p) (hp₁ : p ≤ 1 / 2) :
    1 / 2 ≤ A p ∧ 3 / 4 ≤ B p ∧ G p ≤ 7 / 5 := by
  unfold G A B
  constructor
  · linarith
  constructor <;> linarith

private theorem need_bounds {z : ℝ} (hz₀ : 2 / 5 ≤ z) (hz₁ : z ≤ 1 / 2) :
    3 / 5 ≤ C z ∧ C z ≤ 5 / 8 := by
  unfold C firstNeed secondNeed
  constructor <;> linarith

theorem sales_eq_output (p : ℝ) : X + Y p = G p := by
  unfold X Y G A B
  ring

theorem purchase_equations {p z : ℝ} (hp₀ : 2 / 5 ≤ p) (hp₁ : p ≤ 1 / 2) :
    a p z + b p z = C z ∧ P p * a p z + R p * b p z = C z := by
  obtain ⟨hA, hB, _⟩ := output_bounds hp₀ hp₁
  have hA₀ : A p ≠ 0 := by linarith
  have hB₀ : B p ≠ 0 := by linarith
  have hG₀ : G p ≠ 0 := by unfold G; linarith
  have hP : P p * A p = X := div_mul_cancel₀ X hA₀
  have hR : R p * B p = Y p := div_mul_cancel₀ (Y p) hB₀
  constructor
  · unfold a b
    rw [← add_div, ← mul_add]
    exact (div_eq_iff hG₀).2 rfl
  · calc
      P p * a p z + R p * b p z =
          C z * (P p * A p + R p * B p) / G p := by unfold a b; ring
      _ = C z := by
        rw [hP, hR, sales_eq_output]
        exact (div_eq_iff hG₀).2 rfl

theorem purchase_unique {p z u v : ℝ} (hp₀ : 2 / 5 ≤ p) (hp₁ : p ≤ 1 / 2)
    (hprices : P p ≠ R p) (hquantity : u + v = C z)
    (hcost : P p * u + R p * v = C z) : u = a p z ∧ v = b p z := by
  obtain ⟨hquantity', hcost'⟩ := purchase_equations (z := z) hp₀ hp₁
  have hv : v - b p z = -(u - a p z) := by linarith
  have h : (P p - R p) * (u - a p z) = 0 := by
    calc
      _ = P p * (u - a p z) + R p * (-(u - a p z)) := by ring
      _ = P p * (u - a p z) + R p * (v - b p z) := by rw [hv]
      _ = 0 := by linarith
  have hu := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hprices))
  exact ⟨hu, by linarith⟩

theorem purchase_bounds {p z : ℝ} (hp₀ : 2 / 5 ≤ p) (hp₁ : p ≤ 1 / 2)
    (hz₀ : 2 / 5 ≤ z) (hz₁ : z ≤ 1 / 2) :
    0 < a p z ∧ a p z ≤ A p ∧ 0 < b p z ∧ b p z ≤ B p := by
  obtain ⟨hA, hB, _⟩ := output_bounds hp₀ hp₁
  obtain ⟨hC, hC'⟩ := need_bounds hz₀ hz₁
  have hA₀ : 0 < A p := by linarith
  have hB₀ : 0 < B p := by linarith
  have hC₀ : 0 < C z := by linarith
  have hG₀ : 0 < G p := by unfold G; linarith
  have hCG : C z ≤ G p := by unfold G; linarith
  exact ⟨div_pos (mul_pos hC₀ hA₀) hG₀,
    (div_le_iff₀ hG₀).2 (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hCG hA₀.le),
    div_pos (mul_pos hC₀ hB₀) hG₀,
    (div_le_iff₀ hG₀).2 (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hCG hB₀.le)⟩

theorem invoice_deviations {p z : ℝ} (hp₀ : 2 / 5 ≤ p) (hp₁ : p ≤ 1 / 2)
    (hz₀ : 2 / 5 ≤ z) (hz₁ : z ≤ 1 / 2) (hprices : P p ≠ R p) :
    (a p z < P p * a p z ∧ R p * b p z < b p z ∧ 1 < P p ∧ R p < 1) ∨
    (P p * a p z < a p z ∧ b p z < R p * b p z ∧ P p < 1 ∧ 1 < R p) := by
  obtain ⟨ha, _, hb, _⟩ := purchase_bounds hp₀ hp₁ hz₀ hz₁
  obtain ⟨hquantity, hcost⟩ := purchase_equations (z := z) hp₀ hp₁
  have hbalance : P p * a p z - a p z = -(R p * b p z - b p z) := by linarith
  rcases lt_trichotomy (P p * a p z) (a p z) with h | h | h
  · have h' : b p z < R p * b p z := by linarith
    exact Or.inr ⟨h, h', (mul_lt_mul_iff_left₀ ha).mp (by simpa using h),
      (mul_lt_mul_iff_left₀ hb).mp (by simpa using h')⟩
  · have h' : R p * b p z = b p z := by linarith
    have hP : P p = 1 := mul_right_cancel₀ ha.ne' (by simpa using h)
    have hR : R p = 1 := mul_right_cancel₀ hb.ne' (by simpa using h')
    exact (hprices (hP.trans hR.symm)).elim
  · have h' : R p * b p z < b p z := by linarith
    exact Or.inl ⟨h, h', (mul_lt_mul_iff_left₀ ha).mp (by simpa using h),
      (mul_lt_mul_iff_left₀ hb).mp (by simpa using h')⟩

theorem prices_on_lower_interval {p : ℝ} (hp₀ : 2 / 5 ≤ p) (hp₁ : p ≤ 11 / 25) :
    1 < P p ∧ R p < 1 := by
  have hA : 0 < A p := by unfold A; linarith
  have hB : 0 < B p := by unfold B; linarith
  constructor
  · apply (lt_div_iff₀ hA).2
    unfold A X
    linarith
  · apply (div_lt_iff₀ hB).2
    unfold Y B
    linarith

/-- With joint processing, the two exact physical withdrawals exhaust the pool
and their charges at actual unit cost exhaust the purchase expenditure. -/
theorem pooled_settlement {p z u v : ℝ} (hz₀ : 2 / 5 ≤ z) (hz₁ : z ≤ 1 / 2)
    (hquantity : u + v = C z) (hcost : P p * u + R p * v = C z) :
    unitCost p u v = 1 ∧
    0 < firstNeed z ∧ 0 < secondNeed z ∧
    firstNeed z + secondNeed z = u + v ∧
    unitCost p u v * firstNeed z + unitCost p u v * secondNeed z =
      P p * u + R p * v := by
  obtain ⟨hC, _⟩ := need_bounds hz₀ hz₁
  have hC₀ : C z ≠ 0 := by linarith
  have hunit : unitCost p u v = 1 := by
    unfold unitCost
    rw [hcost, hquantity, div_self hC₀]
  refine ⟨hunit, ?_, ?_, hquantity.symm, ?_⟩
  · unfold firstNeed
    linarith
  · unfold secondNeed
    linarith
  · simpa [hunit, C] using hcost.symm

private theorem first_purchase_lower {p z : ℝ} (hp₀ : 2 / 5 ≤ p) (hp₁ : p ≤ 1 / 2)
    (hz₀ : 2 / 5 ≤ z) (hz₁ : z ≤ 1 / 2) : 3 / 14 ≤ a p z := by
  obtain ⟨hA, hB, hG⟩ := output_bounds hp₀ hp₁
  obtain ⟨hC, _⟩ := need_bounds hz₀ hz₁
  have hG₀ : 0 < G p := by unfold G; linarith
  have hC₀ : 0 ≤ C z := by linarith
  apply (le_div_iff₀ hG₀).2
  calc
    3 / 14 * G p ≤ 3 / 14 * (7 / 5) :=
      mul_le_mul_of_nonneg_left hG (by norm_num)
    _ = (3 / 5) * (1 / 2) := by norm_num
    _ ≤ C z * A p := mul_le_mul hC hA (by norm_num) hC₀

theorem special_need_le_purchase {p z : ℝ} (hp₀ : 2 / 5 ≤ p) (hp₁ : p ≤ 1 / 2)
    (hz₀ : 2 / 5 ≤ z) (hz₁ : z ≤ 1 / 2) : specialNeed z ≤ a p z := by
  have ha := first_purchase_lower hp₀ hp₁ hz₀ hz₁
  unfold specialNeed
  linarith

theorem special_supply_bounds {p z s : ℝ} (hp₀ : 2 / 5 ≤ p) (hp₁ : p ≤ 1 / 2)
    (hz₀ : 2 / 5 ≤ z) (hz₁ : z ≤ 1 / 2) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 5) :
    0 ≤ specialSupply p s ∧ specialSupply p s ≤ A p ∧ specialSupply p s ≤ a p z := by
  have ha := first_purchase_lower hp₀ hp₁ hz₀ hz₁
  unfold specialSupply A
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The priority withdrawal fits in the first purchase. The rest can be filled
from the remaining first-product stock. -/
theorem special_priority {p z s : ℝ} (hp₀ : 2 / 5 ≤ p) (hp₁ : p ≤ 1 / 2)
    (hz₀ : 2 / 5 ≤ z) (hz₁ : z ≤ 1 / 2) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 5) :
    let q := min (specialSupply p s) (specialNeed z)
    0 ≤ q ∧ q ≤ specialSupply p s ∧ q ≤ specialNeed z ∧
      0 ≤ a p z - q ∧ a p z - q ≤ A p - q := by
  obtain ⟨hs, _, hsa⟩ := special_supply_bounds hp₀ hp₁ hz₀ hz₁ hs₀ hs₁
  obtain ⟨_, ha, _, _⟩ := purchase_bounds hp₀ hp₁ hz₀ hz₁
  have hn : 0 ≤ specialNeed z := by unfold specialNeed; linarith
  exact ⟨le_min hs hn, min_le_left _ _, min_le_right _ _,
    sub_nonneg.mpr ((min_le_left _ _).trans hsa), sub_le_sub_right ha _⟩

theorem special_sufficient_iff (p z s : ℝ) :
    specialNeed z ≤ min (specialSupply p s) (specialNeed z) ↔ z ≤ p + s := by
  rw [le_min_iff, and_iff_left (le_refl (specialNeed z))]
  unfold specialNeed specialSupply
  constructor <;> intro h <;> linarith

/-- Identity for the two normalised magnitudes in this benchmark only. -/
theorem physical_reproduction (z : ℝ) :
    firstNeed z + z / 2 = A z ∧
    secondNeed z + (1 - z) = B z ∧
    C z + (z / 2 + (1 - z)) = G z := by
  unfold C G firstNeed secondNeed A B
  exact ⟨by ring, by ring, by ring⟩

end

end Praxis.Material
