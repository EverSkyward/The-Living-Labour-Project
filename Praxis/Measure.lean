import Praxis.Social
import Praxis.Appearance

/- Two relations of the same historical process. Scalar equality is asserted
   only after specifying the projections and the common unit. Neither the
   qualitative difference nor the origin of a category follows from its type. -/
noncomputable section
namespace Praxis.Measure
open Finset

structure Formation where
  retained : ℝ
  necessary : ℝ  -- Specify the division first; First fixes a cost sum, not a wage.
  living : ℝ

structure Return where
  consumed : ℝ
  advanced : ℝ
  received : ℝ

def surplus (f : Formation) := f.living - f.necessary
def value (f : Formation) := f.retained + f.living
def profit (r : Return) := r.received - r.consumed
def exploitation (f : Formation) := surplus f / f.necessary
def yieldRate (r : Return) := profit r / r.advanced

-- This is the first exposition, before quantitative redistribution.
def First (f : Formation) (r : Return) :=
  0 < f.necessary ∧ f.necessary < r.advanced ∧ r.consumed ≤ r.advanced ∧
  r.consumed = f.retained + f.necessary ∧ r.received = value f

variable {f : Formation} {r : Return}

theorem same_amount (h : First f r) : profit r = surplus f := by
  rw [profit,h.2.2.2.2,h.2.2.2.1,value,surplus]
  ring

theorem distinct_measures (h : First f r) (hpos : 0 < surplus f) :
    profit r = surplus f ∧ 0 < yieldRate r ∧ yieldRate r < exploitation f := by
  have hp := h.1.trans h.2.1
  rw [yieldRate,exploitation,same_amount h]
  exact ⟨rfl,div_pos hpos hp,div_lt_div_of_pos_left hpos h.1 h.2.1⟩

-- Which quantity makes the two determinations comparable? Keep the two
-- relations separate also after the opening of competition.
theorem bridge (f : Formation) (r : Return) (hn : 0 < f.necessary) :
    yieldRate r = exploitation f * (f.necessary/r.advanced) +
      ((r.received-value f) - (r.consumed-(f.retained+f.necessary)))/r.advanced := by
  rw [exploitation,← mul_div_assoc,div_mul_cancel₀ _ hn.ne',← add_div,yieldRate]
  congr 1
  unfold profit surplus value
  ring

theorem first_opposition :
    ∃ a b : Formation, ∃ x y : Return,
      First a x ∧ First b y ∧ surplus a = 4 ∧ profit x = 4 ∧
      surplus b = 4 ∧ profit y = 4 ∧
      exploitation a = 1 ∧ exploitation b = 2 ∧
      yieldRate x = 1/4 ∧ yieldRate y = 1/6 ∧
      exploitation a < exploitation b ∧ yieldRate y < yieldRate x := by
  refine ⟨⟨12,4,8⟩,⟨22,2,6⟩,⟨16,16,20⟩,⟨24,24,28⟩,?_⟩
  norm_num [First,profit,surplus,value,exploitation,yieldRate]

-- No change of ownership, redistribution, or delayed sale is needed for this
-- failure. Even in the first case, the entire recorded Return can be identical.
theorem no_inverse :
    ¬ ∃ read : Return → ℝ, ∀ f r, First f r → read r = exploitation f := by
  rintro ⟨k,h⟩
  let x : Return := ⟨16,16,20⟩
  have h₁ := h ⟨12,4,8⟩ x (by norm_num [First,x,value])
  have h₂ := h ⟨14,2,6⟩ x (by norm_num [First,x,value])
  have e := h₁.symm.trans h₂
  norm_num [exploitation,surplus] at e

-- Use the same formation, with unused fixed capital now tied up for longer.
theorem no_forward :
    ¬ ∃ read : Formation → ℝ, ∀ f r, First f r → read f = yieldRate r := by
  rintro ⟨k,h⟩
  let a : Formation := ⟨12,4,8⟩
  have h₁ := h a ⟨16,16,20⟩ (by norm_num [First,a,value])
  have h₂ := h a ⟨16,32,20⟩ (by norm_num [First,a,value])
  have e := h₁.symm.trans h₂
  norm_num [yieldRate,profit] at e

-- Changing the common monetary unit changes neither relative measure.
theorem redénomination {m n k u : ℝ} (hu : 0 < u) :
    (u*m)/(u*n) = m/n ∧ (u*m)/(u*k) = m/k :=
  ⟨mul_div_mul_left _ _ hu.ne',mul_div_mul_left _ _ hu.ne'⟩

variable {I : Type*} [Fintype I]

theorem social_bridge (d : Social.Period I) (h : Social.Admitted d)
    (K : I → ℝ) (hn : 0 < ∑ i, d.n i) (hk : (∑ i, d.n i) < ∑ i, K i)
    (hm : 0 < ∑ i, Social.M d i) :
    (∑ i, Social.profit d i) / (∑ i, K i) =
      ((∑ i, Social.M d i)/(∑ i, d.n i))*((∑ i, d.n i)/(∑ i, K i)) ∧
    (∑ i, Social.profit d i)/(∑ i, K i) < (∑ i, Social.M d i)/(∑ i, d.n i) := by
  rw [h.profit,← mul_div_assoc,div_mul_cancel₀ _ hn.ne']
  exact ⟨rfl,div_lt_div_of_pos_left hm hn hk⟩

-- Once individual appropriations differ, equal rates of profit and unequal
-- rates of exploitation can coexist, even in opposite sectoral rankings.
theorem not_pointwise :
    ∃ d : Social.Period Bool, Social.Admitted d ∧
      (∀ i, Social.gap d i = 0 ∧ d.k i = 8 ∧ Social.profit d i = 4) ∧
      Social.M d false = 2 ∧ Social.M d true = 6 ∧
      (∃ i, Social.M d i < Social.profit d i) ∧
      (∃ j, Social.profit d j < Social.M d j) := by
  let d : Social.Period Bool :=
    ⟨fun _ => 4,fun _ => 4,fun i => if i then 10 else 6,fun _ => 8,fun _ => 12⟩
  refine ⟨d,?_,?_,?_,?_,⟨false,?_⟩,⟨true,?_⟩⟩
  · constructor <;> rw [Fintype.sum_bool,Fintype.sum_bool] <;>
      norm_num [d,Social.W,Social.M,Social.profit]
  · intro i; norm_num [d,Social.gap,Social.profit]
  all_goals norm_num [d,Social.M,Social.profit]

-- The denominator is new value only. The two readings of its division
-- neither include transferred value nor use the money advanced as a base.
def surplusShare (f : Formation) := surplus f / f.living

theorem share_and_rate (hn : 0 < f.necessary) (hs : f.necessary ≤ f.living) :
    0 ≤ surplusShare f ∧ surplusShare f < 1 ∧
    surplusShare f = exploitation f / (1 + exploitation f) ∧
    exploitation f = surplusShare f / (1 - surplusShare f) := by
  have hl := hn.trans_le hs
  have hm : 0 ≤ surplus f := sub_nonneg.mpr hs
  have hu : surplusShare f < 1 :=
    (div_lt_one hl).mpr (sub_lt_self _ hn)
  have he : 0 < 1 + exploitation f := add_pos_of_pos_of_nonneg one_pos (div_nonneg hm hn.le)
  refine ⟨div_nonneg hm hl.le, hu, (eq_div_iff he.ne').mpr ?_,
    (eq_div_iff (sub_pos.mpr hu).ne').mpr ?_⟩ <;>
    unfold surplusShare exploitation surplus <;> field_simp <;> ring

-- Even with arbitrary additional records, switching the ratio cannot
-- change which questions have an exact answer on these histories.
theorem same_questions {H B Z : Type*} (F : H → Formation) (extra : H → B) (ask : H → Z)
    (hn : ∀ h, 0 < (F h).necessary) (hs : ∀ h, (F h).necessary ≤ (F h).living) :
    (∃ read : ℝ → B → Z, ∀ h, read (exploitation (F h)) (extra h) = ask h) ↔
    (∃ read : ℝ → B → Z, ∀ h, read (surplusShare (F h)) (extra h) = ask h) := by
  constructor
  · rintro ⟨read, hread⟩
    refine ⟨fun q => read (q / (1 - q)), fun h => ?_⟩
    simpa only [(share_and_rate (hn h) (hs h)).2.2.2] using hread h
  · rintro ⟨read, hread⟩
    refine ⟨fun e => read (e / (1 + e)), fun h => ?_⟩
    simpa only [(share_and_rate (hn h) (hs h)).2.2.1] using hread h

-- Even before redistribution the profit rate needs a different datum.
-- At zero surplus the rates agree without any restriction on the two weights.
theorem same_share_yield_iff {a b : Formation} {x y : Return}
    (hx : First a x) (hy : First b y) (ha : a.necessary ≤ a.living)
    (hb : b.necessary ≤ b.living) (hq : surplusShare a = surplusShare b) :
    yieldRate x = yieldRate y ↔
      surplus a = 0 ∨ a.necessary / x.advanced = b.necessary / y.advanced := by
  have he : exploitation a = exploitation b := by
    rw [(share_and_rate hx.1 ha).2.2.2, (share_and_rate hy.1 hb).2.2.2, hq]
  have rel {f : Formation} {r : Return} (h : First f r) :
      yieldRate r = exploitation f * (f.necessary / r.advanced) := by
    rw [yieldRate, same_amount h, exploitation, ← mul_div_assoc, div_mul_cancel₀ _ h.1.ne']
  rw [rel hx, rel hy, ← he, ← sub_eq_zero, ← mul_sub, mul_eq_zero, sub_eq_zero]
  simp [exploitation, div_eq_zero_iff, hx.1.ne']

-- Conditional on a common rate for a nonempty population of advances.
-- The two period totals are premises. There is no adjustment law here.
theorem common_yield [Nonempty I] {d : Social.Period I} (h : Social.Admitted d)
    {K : I → ℝ} (hk : ∀ i, 0 < K i) {ρ : ℝ} (hr : ∀ i, Social.profit d i / K i = ρ) :
    ρ = (∑ i, Social.M d i) / (∑ i, K i) ∧
    ∀ i, Social.profit d i - Social.M d i = (ρ - Social.M d i / K i) * K i := by
  have hp (i : I) := (div_eq_iff (hk i).ne').mp (hr i)
  have ht : 0 < ∑ i, K i := sum_pos (fun i _ => hk i) univ_nonempty
  constructor
  · rw [eq_div_iff ht.ne', ← h.profit, mul_sum]
    exact sum_congr rfl fun i _ => (hp i).symm
  · intro i
    rw [hp, sub_mul, div_mul_cancel₀ _ (hk i).ne']

-- Exclusive orders over the same interval. g is the separately established
-- net gain on the released funds, not an assumed market rate of return.
theorem alternative_use {x y : Return} (hx : 0 < x.advanced)
    (hxy : x.advanced < y.advanced) (g : ℝ) :
    (profit y < profit x + g ↔
      (profit y - profit x) / (y.advanced - x.advanced) < g / (y.advanced - x.advanced)) ∧
    (g = (y.advanced - x.advanced) * yieldRate y →
      (profit y < profit x + g ↔ yieldRate y < yieldRate x)) := by
  constructor
  · rw [div_lt_div_iff_of_pos_right (sub_pos.mpr hxy)]
    constructor <;> intro <;> linarith
  · intro hg
    have hy : yieldRate y * y.advanced = profit y :=
      div_mul_cancel₀ _ (hx.trans hxy).ne'
    rw [hg, show yieldRate x = profit x / x.advanced from rfl, lt_div_iff₀ hx]
    constructor <;> intro h <;> linarith only [hy, h]

-- Each plan is a complete alternative for the same time window. Vary only
-- the funding decision, within an independently specified family. No single
-- decision has to cover the union. Passing all three tests is not execution.
theorem funding_comparison {P : Type*} (T A T' A' : Set P) (offers : Set (Set P)) :
    (∀ R ∈ offers, T ∩ A ∩ R = T' ∩ A' ∩ R) ↔
    T ∩ A ∩ ⋃₀ offers = T' ∩ A' ∩ ⋃₀ offers := by
  constructor
  · intro agree
    ext p
    by_cases hp : p ∈ ⋃₀ offers
    · obtain ⟨R, hR, h⟩ := Set.mem_sUnion.mp hp
      have same := Set.ext_iff.mp (agree R hR) p
      simpa only [Set.mem_inter_iff, hp, h, and_true] using same
    · simp only [Set.mem_inter_iff, hp, and_false]
  · intro agree R hR
    ext p
    by_cases h : p ∈ R
    · have hp : p ∈ ⋃₀ offers := Set.mem_sUnion.mpr ⟨R, hR, h⟩
      have same := Set.ext_iff.mp agree p
      simpa only [Set.mem_inter_iff, hp, h, and_true] using same
    · simp only [Set.mem_inter_iff, h, and_false]

-- f.necessary covers the year's actual work. v is the variable advance
-- tied up, not the sum paid over the year. No bound on annual cost by the
-- amount advanced is assumed; recovery and reuse must be checked separately.
theorem annual_comparison (hn : 0 < f.necessary) (hs : 0 < surplus f)
    (he : profit r = surplus f) {v : ℝ} (hv : 0 < v) (hk : v < r.advanced) :
    yieldRate r < surplus f / v ∧
    (exploitation f < yieldRate r ↔ r.advanced < f.necessary) := by
  rw [yieldRate, he, exploitation]
  constructor
  · exact div_lt_div_of_pos_left hs hv hk
  · rw [div_lt_div_iff₀ hn (hv.trans hk), mul_lt_mul_iff_right₀ hs]

-- For a fully sold scope with independently comparable labour magnitudes,
-- can ANY common positive monetary expression meet both totals? The
-- existential witness tests compatibility; it is not an observation.
theorem common_unit {c n l sales cost : ℝ} (hw : 0 < c + l) (hx : 0 < sales) :
    (∃ u : ℝ, 0 < u ∧ sales = u * (c + l) ∧ sales - cost = u * (l - n)) ↔
    cost * (c + l) = sales * (c + n) := by
  constructor
  · rintro ⟨u, _, hprice, hprofit⟩
    have hcost : cost = u * (c + n) := by linarith
    rw [hcost, hprice]
    ring
  · intro h
    refine ⟨sales / (c + l), div_pos hx hw,
      (div_mul_cancel₀ _ hw.ne').symm, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hw.ne']
    linarith

-- Whole candidate sales records for the same production history. The old
-- sales field is replaced, never used to construct the independent offers.
def salesOptions (d : Social.Period I) (offers : Set (I → ℝ)) : Set (I → ℝ) :=
  {x | x ∈ offers ∧ Social.Admitted {d with X := x}}

theorem sales_test (d : Social.Period I) (offers : Set (I → ℝ)) (x : I → ℝ) :
    x ∈ salesOptions d offers ↔
      x ∈ offers ∧ (∑ i, x i) = ∑ i, Social.W d i ∧ (∑ i, Social.gap d i) = 0 := by
  exact and_congr_right' (Social.test {d with X := x})

-- Given the very same outside restrictions, when does changing the
-- production record leave *every* judgment on prospective sales intact?
-- In particular, two different failures can both exclude every offer.
theorem sales_comparison (d e : Social.Period I) (offers : Set (I → ℝ)) :
    salesOptions d offers = salesOptions e offers ↔
      (salesOptions d offers = ∅ ∧ salesOptions e offers = ∅) ∨
      ((∑ i, Social.W d i) = ∑ i, Social.W e i ∧
        (∑ i, Social.gap d i) = 0 ∧ (∑ i, Social.gap e i) = 0) := by
  constructor
  · intro same
    rcases Set.eq_empty_or_nonempty (salesOptions d offers) with empty | ⟨x, hx⟩
    · exact Or.inl ⟨empty, same.symm.trans empty⟩
    · obtain ⟨_, hd, gd⟩ := (sales_test d offers x).mp hx
      obtain ⟨_, he, ge⟩ := (sales_test e offers x).mp (same ▸ hx)
      exact Or.inr ⟨hd.symm.trans he, gd, ge⟩
  · rintro (⟨hd, he⟩ | ⟨hw, gd, ge⟩)
    · exact hd.trans he.symm
    · ext x
      rw [sales_test, sales_test, hw, gd, ge]

end Praxis.Measure
