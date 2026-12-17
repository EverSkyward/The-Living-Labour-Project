import Praxis.Social

/- Arbitrary finite sectors. Only differences of the observed changes in
   receipts per advance matter. No reference allocation is assumed.
   Conditions on reaction slopes are independent, refutable restrictions. -/
noncomputable section
namespace Praxis.Pressure
open Finset Filter Topology
variable {I : Type*} [Fintype I] {p r z u a : I → ℝ}

def realized (p r : I → ℝ) := ∑ i, p i * r i

theorem difference (p r : I → ℝ) (hp : ∑ i, p i = 1) (i : I) :
    Social.impulse p r i = p i * (r i - realized p r) := by
  have h (j : I) : p i*p j*(r i-r j) = (p i*r i)*p j - p i*(p j*r j) := by ring
  simp_rw [Social.impulse,h,sum_sub_distrib,← mul_sum,hp,realized]
  ring

-- β is additional mobility, f is the fraction of the full adjustment executed.
theorem relative_motion {d : Social.Period I} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hk : d.k = p) (hr : ∀ i, Social.profit d i = p i*r i)
    (hg : 0 < ∑ i, d.X i) (β f : ℝ) (i : I)
    (hz : z i = p i + f*((d.X i+β*Social.impulse p r i)/(∑ j, d.X j)-p i)) :
    (z i-p i)/p i = f*(1+β)/(∑ j, d.X j)*(r i-realized p r) := by
  have hi := hp i
  have he := Social.after_sales d hs hk hr i
  rw [difference _ _ hs] at he
  rw [hz,difference _ _ hs]
  field_simp
  linear_combination -f * he

def RangeBound (r : I → ℝ) (L U : ℝ) := ∀ i, L ≤ r i ∧ r i ≤ U

-- A test on realized inter-departmental differences; the common movement b
-- drops out of every comparison. The coefficient a is measured separately.
structure Step (p r z u a : I → ℝ) (d c b : ℝ) : Prop where
  positive : ∀ i, 0 < p i
  sum : ∑ i, p i = 1
  execution : ∀ i, (z i-p i)/p i = d*(r i-realized p r)
  response : ∀ i, u i = r i-a i*((z i-p i)/p i)+b
  band : ∀ i, c ≤ a i*d ∧ a i*d ≤ 1

theorem bracket {d c b L U : ℝ} (h : Step p r z u a d c b)
    (hr : RangeBound r L U) :
    RangeBound u ((1-c)*L+c*realized p r+b) ((1-c)*U+c*realized p r+b) := by
  have hl : L ≤ realized p r := by
    have hh := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hr i).1 (h.positive i).le
    rwa [← sum_mul,h.sum,one_mul] at hh
  have hu : realized p r ≤ U := by
    have hh := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hr i).2 (h.positive i).le
    rwa [← sum_mul,h.sum,one_mul] at hh
  intro i
  rw [h.response,h.execution]
  have hv := sub_nonneg.mpr (h.band i).1
  have hw := sub_nonneg.mpr (h.band i).2
  constructor
  · linarith only [mul_nonneg hw (sub_nonneg.mpr (hr i).1),mul_nonneg hv (sub_nonneg.mpr hl)]
  · linarith only [mul_nonneg hw (sub_nonneg.mpr (hr i).2),mul_nonneg hv (sub_nonneg.mpr hu)]

def floorPath (L : ℝ) (c b avg : ℕ → ℝ) : ℕ → ℝ
  | 0 => L
  | n+1 => (1-c n)*floorPath L c b avg n + c n*avg n+b n

theorem bound {p r a : ℕ → I → ℝ} {d c b : ℕ → ℝ} {L U : ℝ}
    (hs : ∀ n, Step (p n) (r n) (p (n+1)) (r (n+1)) (a n) (d n) (c n) (b n))
    (hi : RangeBound (r 0) L U) (n : ℕ) (i j : I) :
    |r n i-r n j| ≤ (U-L)*∏ k ∈ range n, (1-c k) := by
  let av := fun t => realized (p t) (r t)
  let lo := floorPath L c b av
  let up := floorPath U c b av
  have hb (k : ℕ) : RangeBound (r k) (lo k) (up k) := by
    induction k with
    | zero => exact hi
    | succ k ih => exact bracket (hs k) ih
  have he (k : ℕ) : up k-lo k = (U-L)*∏ t ∈ range k, (1-c t) := by
    induction k with
    | zero => simp [up,lo,floorPath]
    | succ k ih =>
      rw [prod_range_succ,← mul_assoc,← ih]
      change (1-c k)*up k+c k*av k+b k-((1-c k)*lo k+c k*av k+b k) = _
      ring
  rw [← he]
  exact abs_le.mpr ⟨by linarith [(hb n i).1,(hb n j).2],by linarith [(hb n j).1,(hb n i).2]⟩

theorem equalize {p r a : ℕ → I → ℝ} {d c b : ℕ → ℝ} {L U : ℝ}
    (hs : ∀ n, Step (p n) (r n) (p (n+1)) (r (n+1)) (a n) (d n) (c n) (b n))
    (hi : RangeBound (r 0) L U)
    (hc : Tendsto (fun n => ∏ k ∈ range n, (1-c k)) atTop (𝓝 0)) (i j : I) :
    Tendsto (fun n => r n i-r n j) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq,sub_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => bound hs hi n i j)
    (by simpa using hc.const_mul (U-L))

theorem steady {c : ℝ} (hl : 0 < c) (hu : c ≤ 1) :
    Tendsto (fun n => ∏ _k ∈ range n, (1-c)) atTop (𝓝 0) := by
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hu)
    (by linarith : 1-c < 1)

end Praxis.Pressure
