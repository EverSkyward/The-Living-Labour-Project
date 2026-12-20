import Praxis.Measure

/- A proposed common return is tested, not imposed as an adjustment rule.
   Production and purchase records are given independently of the proposal.
   X is the amount for a whole batch, never the price of an unspecified unit. -/
noncomputable section
namespace Praxis.Transformation
open Finset Social

variable {I : Type*} [Fintype I] [Nonempty I] {K : I → ℝ}

-- A common rate can be computed by another route. It and the associated
-- batch prices must still satisfy a joint restriction to represent this
-- division of the given surplus, including deviations already in costs.
theorem common_test (d : Period I) (hk : ∀ i, 0 < K i) (r : ℝ) :
    (Admitted d ∧ ∀ i, profit d i / K i = r) ↔
      (∑ i, gap d i) = 0 ∧ r = (∑ i, M d i) / (∑ i, K i) ∧
        ∀ i, d.X i - W d i = gap d i + (r * K i - M d i) := by
  have ht : 0 < ∑ i, K i := sum_pos (fun i _ => hk i) univ_nonempty
  constructor
  · rintro ⟨ad, hr⟩
    refine ⟨((test d).mp ad).2, (Measure.common_yield ad hk hr).1, fun i => ?_⟩
    linarith [division d i, (div_eq_iff (hk i).ne').mp (hr i)]
  · rintro ⟨hg, hm, hx⟩
    have hp (i : I) : profit d i = r * K i := by linarith [division d i, hx i]
    refine ⟨⟨?_, ?_⟩, fun i => (div_eq_iff (hk i).ne').mpr (hp i)⟩
    · rw [← sub_eq_zero, ← sum_sub_distrib]
      simp_rw [hx, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [hg, (eq_div_iff ht.ne').mp hm, sub_self, add_zero]
    · simp_rw [hp, ← mul_sum]
      exact (eq_div_iff ht.ne').mp hm

-- Two independently specified cases with the SAME advances. No claim
-- that history moves between them, nor that either sale takes place.
theorem change_at_common_rate {d e : Period I} (hd : Admitted d) (he : Admitted e)
    (hk : ∀ i, 0 < K i) {r s : ℝ} (hr : ∀ i, profit d i / K i = r)
    (hs : ∀ i, profit e i / K i = s) (i : I) :
    e.X i - d.X i = (e.k i - d.k i) +
      K i / (∑ j, K j) * ((∑ j, M e j) - (∑ j, M d j)) := by
  have a := (div_eq_iff (hk i).ne').mp (hr i)
  have b := (div_eq_iff (hk i).ne').mp (hs i)
  rw [(Measure.common_yield hd hk hr).1, profit] at a
  rw [(Measure.common_yield he hk hs).1, profit] at b
  rw [show e.X i - d.X i = (e.k i - d.k i) +
      ((e.X i - e.k i) - (d.X i - d.k i)) by ring, b, a]
  ring

-- Transfers already embodied in purchased items can offset, or even
-- reverse, a deviation of output price from value. Use 0 ≤ t ≤ 2 in
-- the economic example. The algebraic equalities hold for every t.
def purchaseCases (t : ℝ) : Period Bool :=
  ⟨fun i => if i then 5 + t else 3 - t,
   fun i => if i then 3 else 5, fun i => if i then 6 else 10,
   fun _ => 8, fun _ => 12⟩

theorem masked (t : ℝ) :
    let d := purchaseCases t
    Admitted d ∧ (∀ i, profit d i / 8 = 1/2 ∧ M d i = d.n i) ∧
      profit d true - M d true = 1 ∧ gap d true = -t ∧ d.X true - W d true = 1 - t := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [purchaseCases, W]; ring
  · norm_num [Fintype.sum_bool, purchaseCases, M, profit]
  · intro i; cases i <;> norm_num [purchaseCases, M, profit]
  · norm_num [purchaseCases, M, profit]
  · simp [purchaseCases, gap]; ring
  · simp [purchaseCases, W]; ring

-- On the admitted histories the total advance is known from the retained
-- record. No equalisation of individual returns is needed. Existence of a
-- function is not a procedure for measuring labour from realised receipts.
omit [Nonempty I] in
theorem rate_information {H R : Type*} (d : H → Period I) (record : H → R)
    (advance : R → ℝ) (ha : ∀ h, 0 < advance (record h)) (ok : ∀ h, Admitted (d h)) :
    (∃ f : R → ℝ, ∀ h, f (record h) = (∑ i, profit (d h) i) / advance (record h)) ↔
    (∃ g : R → ℝ, ∀ h, g (record h) = ∑ i, M (d h) i) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun x => f x * advance x, fun h => ?_⟩
    dsimp only
    rw [hf, div_mul_cancel₀ _ (ha h).ne', (ok h).profit]
  · rintro ⟨g, hg⟩
    refine ⟨fun x => g x / advance x, fun h => ?_⟩
    dsimp only
    rw [hg, (ok h).profit]

-- A stronger question: can the same record determine the price of ONE
-- specified batch? This time a common return is essential to the argument.
theorem price_information {H R : Type*} (d : H → Period I) (record : H → R)
    (i : I) (cost : R → ℝ) (capital : R → I → ℝ) (rate : H → ℝ)
    (hc : ∀ h, (d h).k i = cost (record h)) (hk : ∀ h j, 0 < capital (record h) j)
    (ok : ∀ h, Admitted (d h))
    (hr : ∀ h j, profit (d h) j / capital (record h) j = rate h) :
    (∃ f : R → ℝ, ∀ h, f (record h) = (d h).X i) ↔
    (∃ g : R → ℝ, ∀ h, g (record h) = ∑ j, M (d h) j) := by
  have total (h : H) : 0 < ∑ j, capital (record h) j :=
    sum_pos (fun j _ => hk h j) univ_nonempty
  have eq (h : H) := (Measure.common_yield (ok h) (hk h) (hr h)).1
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun x => (f x - cost x) / capital x i * (∑ j, capital x j), fun h => ?_⟩
    dsimp only
    rw [hf, ← hc h, ← profit, hr, eq, div_mul_cancel₀ _ (total h).ne']
  · rintro ⟨g, hg⟩
    refine ⟨fun x => cost x + g x / (∑ j, capital x j) * capital x i, fun h => ?_⟩
    dsimp only
    rw [hg, ← eq h, ← (div_eq_iff (hk h i).ne').mp (hr h i), profit, hc]
    ring

-- Membership and advances can both change. This compares aggregate
-- returns, without assuming a common rate or a law of motion.
omit [Nonempty I] in
theorem aggregate_change {J : Type*} [Fintype J] {d : Period I} {e : Period J}
    (hd : Admitted d) (he : Admitted e) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let r := (∑ i, profit d i) / a
    let s := (∑ j, profit e j) / b
    (s - r) * b = ((∑ j, M e j) - ∑ i, M d i) - r * (b - a) := by
  dsimp only
  rw [hd.profit, he.profit, sub_mul, div_mul_cancel₀ _ hb.ne', mul_sub,
    div_mul_cancel₀ _ ha.ne']
  ring

-- A forecast only enters this test if the seller can and does refuse
-- less. The required profit is recorded before sale, not imputed from M.
-- No common rate, sign of profit, or free choice of buyers is presumed.
omit [Nonempty I] in
theorem profit_room {d : Period I} (hd : Admitted d) (required : I → ℝ)
    (met : ∀ j, required j ≤ profit d j) (i : I) :
    0 ≤ profit d i - required i ∧
    profit d i - required i ≤ (∑ j, M d j) - ∑ j, required j := by
  refine ⟨sub_nonneg.mpr (met i), ?_⟩
  rw [← hd.profit, ← sum_sub_distrib]
  exact single_le_sum (f := fun j => profit d j - required j)
    (fun j _ => sub_nonneg.mpr (met j)) (mem_univ i)

-- If the claims exhaust the surplus, the only possible sale is at all
-- the floors together. It must still be an actual joint offer; matching
-- each price to a DIFFERENT offer would not suffice.
omit [Nonempty I] in
theorem binding_offers (d : Period I) (offers : Set (I → ℝ)) (required : I → ℝ)
    (full : (∑ j, required j) = ∑ j, M d j) (x : I → ℝ) :
    x ∈ Measure.salesOptions d {y | y ∈ offers ∧ ∀ j, required j ≤ y j - d.k j} ↔
      x ∈ offers ∧ (∑ j, gap d j) = 0 ∧ ∀ j, x j = d.k j + required j := by
  constructor
  · rintro ⟨⟨hx, met⟩, hd⟩
    refine ⟨hx, ((test _).mp hd).2, fun i => ?_⟩
    have h : x i - d.k i - required i ≤ (∑ j, M d j) - ∑ j, required j :=
      (profit_room hd required met i).2
    rw [full, sub_self] at h
    linarith [met i]
  · rintro ⟨hx, hg, exactPrice⟩
    rw [Measure.sales_test]
    refine ⟨⟨hx, fun i => by rw [exactPrice]; linarith⟩, ?_, hg⟩
    have total : (∑ j, d.k j) = ∑ j, (d.c j + d.n j) := by
      simpa only [gap, sum_sub_distrib, sub_eq_zero] using hg
    simp_rw [exactPrice, sum_add_distrib, total, full, W, M, sum_add_distrib, sum_sub_distrib]
    ring

-- Each t names one person's time slice, even when several batches share
-- it. A ceiling is a separate economic hypothesis about its social weight.
-- 'part' may split credit across batches in any way consistent with it.
omit [Nonempty I] in
theorem time_balance {T : Type*} (times : Finset T) (part : I → T → ℝ)
    (cap : T → ℝ) {d : Period I} (hd : Admitted d)
    (covered : ∀ i, d.l i = ∑ t ∈ times, part i t) (required : I → ℝ) :
    (∑ t ∈ times, cap t) - (∑ i, d.n i) - (∑ i, required i) =
      (∑ t ∈ times, (cap t - ∑ i, part i t)) + ∑ i, (profit d i - required i) := by
  rw [sum_sub_distrib, sum_sub_distrib, hd.profit, sum_comm (s := times)]
  simp_rw [M, covered, sum_sub_distrib]
  ring

omit [Nonempty I] in
theorem time_ceiling {T : Type*} (times : Finset T) (part : I → T → ℝ)
    (cap : T → ℝ) {d : Period I} (hd : Admitted d)
    (covered : ∀ i, d.l i = ∑ t ∈ times, part i t)
    (bounded : ∀ t ∈ times, (∑ i, part i t) ≤ cap t)
    (required : I → ℝ) (met : ∀ i, required i ≤ profit d i) :
    (∑ i, d.n i) + (∑ i, required i) ≤ ∑ t ∈ times, cap t ∧
    ((∑ i, d.n i) + (∑ i, required i) = (∑ t ∈ times, cap t) ↔
      (∀ t ∈ times, (∑ i, part i t) = cap t) ∧ ∀ i, d.X i = d.k i + required i) := by
  have a := time_balance times part cap hd covered required
  have h₁ (t) (ht : t ∈ times) := sub_nonneg.mpr (bounded t ht)
  have h₂ (i) (_ : i ∈ univ) := sub_nonneg.mpr (met i)
  have p := sum_nonneg h₁
  have q := sum_nonneg h₂
  refine ⟨by linarith, ?_⟩
  constructor
  · intro e
    have ht := (sum_eq_zero_iff_of_nonneg h₁).mp (by linarith)
    have hp := (sum_eq_zero_iff_of_nonneg h₂).mp (by linarith)
    refine ⟨fun t h => (sub_eq_zero.mp (ht t h)).symm, fun i => ?_⟩
    have := hp i (mem_univ i)
    unfold profit at this
    linarith
  · rintro ⟨ht, hx⟩
    have t := (sum_eq_zero_iff_of_nonneg h₁).mpr (fun j hj => sub_eq_zero.mpr (ht j hj).symm)
    have i := (sum_eq_zero_iff_of_nonneg h₂).mpr (fun j _ => by rw [profit, hx]; ring)
    linarith

end Praxis.Transformation
