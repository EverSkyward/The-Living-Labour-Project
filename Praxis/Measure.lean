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
  necessary : ℝ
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

end Praxis.Measure
