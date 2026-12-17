import Praxis.Basic

namespace Praxis.Parts

noncomputable section

-- Circulating advances u and v are used up; only d of the fixed advance F is used up.
theorem cost_price_and_advance
    {d F u v X k K π : ℝ} (hd : 0 < d) (hdF : d < F)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hk : k = d + u + v) (hK : K = F + u + v) (hπ : π = X - k) :
    0 < k ∧ k < K ∧ K - k = F - d ∧
      π / K = (X - d - u - v) / (F + u + v) ∧
      π - (X - K) = F - d ∧
      π / K - (X - K) / K = (F - d) / K := by
  have hKpos : 0 < K := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_, by linarith, ?_⟩
  · rw [hπ, hk, hK]
    congr 1
    ring
  · rw [← sub_div]
    congr 1
    linarith

theorem profit_rate_order_at_same_price_and_cost
    {X k K K' : ℝ} (hK : 0 < K) (hKK' : K < K') :
    ((X - k) / K' < (X - k) / K ↔ k < X) ∧
      ((X - k) / K' = (X - k) / K ↔ X = k) ∧
      ((X - k) / K' > (X - k) / K ↔ X < k) := by
  have hK' : 0 < K' := hK.trans hKK'
  have hprod : 0 < K' * K := mul_pos hK' hK
  have hdifference :
      (X - k) / K - (X - k) / K' = (X - k) * (K' - K) / (K' * K) := by
    field_simp
  have hgap : 0 < K' - K := sub_pos.mpr hKK'
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hnum := (lt_div_iff₀ hprod).mp (hdifference ▸ sub_pos.mpr h)
      exact sub_pos.mp (pos_of_mul_pos_left (by simpa using hnum) hgap.le)
    · intro h
      apply sub_pos.mp
      rw [hdifference]
      exact div_pos (mul_pos (sub_pos.mpr h) hgap) hprod
  · constructor
    · intro h
      have hz : (X - k) * (K' - K) / (K' * K) = 0 :=
        hdifference ▸ sub_eq_zero.mpr h.symm
      rcases (div_eq_zero_iff.mp hz) with hnum | hden
      · rcases (mul_eq_zero.mp hnum) with hsub | hsub
        · exact sub_eq_zero.mp hsub
        · exact (hgap.ne' hsub).elim
      · exact (hprod.ne' hden).elim
    · intro h
      simp [h]
  · constructor
    · intro h
      have hnum := (div_lt_iff₀ hprod).mp (hdifference ▸ sub_neg.mpr h)
      exact sub_neg.mp (neg_of_mul_neg_left (by simpa using hnum) hgap.le)
    · intro h
      apply sub_neg.mp
      rw [hdifference]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) hgap) hprod

-- The common rate divides the given surplus in proportion to the two advances.
theorem equal_rate_split_iff
    {M K J π g : ℝ} (hK : 0 < K) (hJ : 0 < J) :
    (π + g = M ∧ π / K = g / J) ↔
      (π = M * K / (K + J) ∧ g = M * J / (K + J)) := by
  have hsum : 0 < K + J := add_pos hK hJ
  constructor
  · rintro ⟨htotal, hrate⟩
    have hcross : π * J = g * K := (div_eq_div_iff hK.ne' hJ.ne').mp hrate
    constructor
    · apply (eq_div_iff hsum.ne').mpr
      rw [← htotal]
      rw [mul_add, add_mul, hcross]
    · apply (eq_div_iff hsum.ne').mpr
      rw [← htotal]
      rw [mul_add, add_mul, hcross, add_comm]
  · rintro ⟨rfl, rfl⟩
    constructor
    · rw [← add_div, ← mul_add, mul_div_cancel_right₀ _ hsum.ne']
    · apply (div_eq_div_iff hK.ne' hJ.ne').mpr
      ring

theorem merchant_profit_positive_and_total_preserved
    {M K J π g : ℝ} (hM : 0 < M) (hK : 0 < K) (hJ : 0 < J)
    (htotal : π + g = M) (hrate : π / K = g / J) :
    0 < g ∧ π < M ∧ π + g = M := by
  have hg : 0 < g := by
    rw [((equal_rate_split_iff hK hJ).mp ⟨htotal, hrate⟩).2]
    exact div_pos (mul_pos hM hJ) (add_pos hK hJ)
  exact ⟨hg, by linarith, htotal⟩

-- S is the surplus before rent; π is gross of interest but net of rent.
theorem functional_capital_split_iff
    {S π E I R : ℝ} (hπ : π = S - R) :
    π = E + I ↔ S = E + I + R := by
  constructor <;> intro h <;> linarith

theorem same_total_distinct_functional_capital_splits :
    ∃ S π R E I E' I' : ℝ,
      0 < R ∧ 0 < E ∧ 0 < I ∧ 0 < E' ∧ 0 < I' ∧
        π = S - R ∧ π = E + I ∧ π = E' + I' ∧
        S = E + I + R ∧ S = E' + I' + R ∧ E ≠ E' := by
  refine ⟨12, 10, 2, 6, 4, 7, 3, ?_⟩
  norm_num

-- A rent candidate is the revenue left after covering cost and the average profit.
theorem differential_rent_candidate
    {P q q₀ c K a R R₀ : ℝ}
    (hR : R = P * q - c - a * K) (hR₀ : R₀ = P * q₀ - c - a * K) :
    R - R₀ = P * (q - q₀) := by
  rw [hR, hR₀]
  ring

theorem rent_lower_bound_from_worst_land
    {P q q₀ c K a R R₀ : ℝ}
    (hP : 0 < P) (hq : q₀ ≤ q) (hR₀ : 0 < R₀)
    (hworst : a * K ≤ P * q₀ - c - R₀)
    (hbetter : P * q - c - R = P * q₀ - c - R₀) :
    c + a * K + R₀ ≤ P * q₀ ∧
      (c + a * K) / P < q₀ ∧
      R = R₀ + P * (q - q₀) ∧ R₀ ≤ R ∧ P * (q - q₀) < R := by
  have hgap : 0 ≤ P * (q - q₀) := mul_nonneg hP.le (sub_nonneg.mpr hq)
  have hrent : R = R₀ + P * (q - q₀) := by
    rw [mul_sub]
    linarith
  refine ⟨by linarith, (div_lt_iff₀ hP).mpr ?_, hrent, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

theorem lower_discount_rate_raises_land_price
    {R iLow iHigh : ℝ} (hR : 0 < R) (hLow : 0 < iLow) (hRates : iLow < iHigh) :
    R / iHigh < R / iLow ∧
      iLow * (R / iLow) = R ∧ iHigh * (R / iHigh) = R := by
  have hHigh : 0 < iHigh := hLow.trans hRates
  refine ⟨?_, ?_, ?_⟩
  · apply (div_lt_div_iff₀ hHigh hLow).mpr
    exact mul_lt_mul_of_pos_left hRates hR
  · field_simp
  · field_simp

-- The advance is (1 + k) * v and the volume of profit is e * v.
theorem profit_rate_from_composition
    {e k v : ℝ} (hk : 0 ≤ k) (hv : 0 < v) :
    (e * v) / ((1 + k) * v) = e / (1 + k) := by
  have hden : 0 < 1 + k := by linarith
  field_simp

theorem profit_rate_decreases_iff
    {e e' k k' : ℝ} (hk : 0 ≤ k) (hkk' : k < k') :
    e' / (1 + k') < e / (1 + k) ↔ e' * (1 + k) < e * (1 + k') := by
  have hden : 0 < 1 + k := by linarith
  have hden' : 0 < 1 + k' := by linarith
  exact div_lt_div_iff₀ hden' hden

theorem falling_rate_rising_profit_volume_example :
    ∃ e e' k k' v v' : ℝ,
      0 < e ∧ e < e' ∧ 0 ≤ k ∧ k < k' ∧ 0 < v ∧ 0 < v' ∧
        e' / (1 + k') < e / (1 + k) ∧ e * v < e' * v' := by
  refine ⟨1, 3 / 2, 1, 3, 10, 10, ?_⟩
  norm_num

theorem rising_rate_falling_profit_volume_example :
    ∃ e e' k k' v v' : ℝ,
      0 < e ∧ e < e' ∧ 0 ≤ k ∧ k < k' ∧ 0 < v ∧ 0 < v' ∧
        e / (1 + k) < e' / (1 + k') ∧ e' * v' < e * v := by
  refine ⟨1, 2, 1, 2, 10, 4, ?_⟩
  norm_num

theorem falling_rate_falling_profit_volume_example :
    ∃ e e' k k' v v' : ℝ,
      0 < e ∧ e < e' ∧ 0 ≤ k ∧ k < k' ∧ 0 < v ∧ 0 < v' ∧
        e' / (1 + k') < e / (1 + k) ∧ e' * v' < e * v := by
  refine ⟨1, 3 / 2, 1, 3, 10, 4, ?_⟩
  norm_num

end

end Praxis.Parts
