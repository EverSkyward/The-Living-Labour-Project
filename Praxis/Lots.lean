import Praxis.Basic

namespace Praxis.Lots

noncomputable section

/-- The retained quantity and value are `a` and `b`; the marginal lot contributes `x`
units at individual value `u`. -/
def average (a b u x : ℝ) : ℝ :=
  (b + u * x) / (a + x)

theorem average_le {a b u x y : ℝ} (hb : b ≤ u * a)
    (hx : 0 < a + x) (hxy : x ≤ y) :
    average a b u x ≤ average a b u y := by
  have hy : 0 < a + y := by linarith
  unfold average
  apply (div_le_div_iff₀ hx hy).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hxy)]

theorem average_lt {a b u x y : ℝ} (hb : b < u * a)
    (hx : 0 < a + x) (hxy : x < y) :
    average a b u x < average a b u y := by
  have hy : 0 < a + y := by linarith
  unfold average
  apply (div_lt_div_iff₀ hx hy).2
  nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hxy)]

/-- The same average expressed in terms of total regulated quantity `t`. -/
def price (a b u t : ℝ) : ℝ :=
  (b + u * (t - a)) / t

def segment (a q : ℝ) : Set ℝ :=
  {t | 0 < t ∧ a ≤ t ∧ t ≤ a + q}

theorem price_eq_average (a b u t : ℝ) :
    price a b u t = average a b u (t - a) := by
  have h : a + (t - a) = t := by ring
  simp only [price, average, h]

theorem price_monotoneOn {a b u : ℝ} (hb : b ≤ u * a) :
    MonotoneOn (price a b u) (Set.Ioi 0) := by
  intro s hs t _ hst
  change 0 < s at hs
  rw [price_eq_average, price_eq_average]
  exact average_le hb (by linarith) (sub_le_sub_right hst a)

theorem price_strictMonoOn {a b u : ℝ} (hb : b < u * a) :
    StrictMonoOn (price a b u) (Set.Ioi 0) := by
  intro s hs t _ hst
  change 0 < s at hs
  rw [price_eq_average, price_eq_average]
  exact average_lt hb (by linarith) (sub_lt_sub_right hst a)

theorem price_continuousOn (a b u : ℝ) :
    ContinuousOn (price a b u) (Set.Ioi 0) := by
  unfold price
  exact (continuous_const.add (continuous_const.mul
    (continuous_id.sub continuous_const))).continuousOn.div continuous_id.continuousOn
    (fun _ ht => ne_of_gt ht)

/-- The second lot starts with the entire first lot retained. -/
theorem price_at_seam (a b u q v : ℝ) :
    price a b u (a + q) = price (a + q) (b + u * q) v (a + q) := by
  simp [price, add_sub_cancel_left]

/-- Up to the seam, only the first lot varies. Beyond it, the first lot is full
and only the second lot varies. -/
def joinedPrice (a b u q v t : ℝ) : ℝ :=
  (b + u * (min t (a + q) - a) + v * max (t - (a + q)) 0) / t

theorem joinedPrice_left {a b u q v t : ℝ} (ht : t ≤ a + q) :
    joinedPrice a b u q v t = price a b u t := by
  simp [joinedPrice, price, min_eq_left ht, max_eq_right (sub_nonpos.mpr ht)]

theorem joinedPrice_right {a b u q v t : ℝ} (ht : a + q ≤ t) :
    joinedPrice a b u q v t = price (a + q) (b + u * q) v t := by
  simp [joinedPrice, price, min_eq_right ht, max_eq_left (sub_nonneg.mpr ht),
    add_sub_cancel_left]

theorem joinedPrice_continuousOn (a b u q v : ℝ) :
    ContinuousOn (joinedPrice a b u q v) (Set.Ioi 0) := by
  unfold joinedPrice
  have hfirst : Continuous (fun t : ℝ => min t (a + q) - a) :=
    (continuous_id.min continuous_const).sub continuous_const
  have hsecond : Continuous (fun t : ℝ => max (t - (a + q)) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  exact ((continuous_const.add (continuous_const.mul hfirst)).add
    (continuous_const.mul hsecond)).continuousOn.div continuous_id.continuousOn
    (fun _ ht => ne_of_gt ht)

theorem joinedPrice_monotoneOn {a b u q v : ℝ} (hb : b ≤ u * a)
    (hb' : b + u * q ≤ v * (a + q)) :
    MonotoneOn (joinedPrice a b u q v) (Set.Ioi 0) := by
  intro s hs t ht hst
  by_cases htLeft : t ≤ a + q
  · rw [joinedPrice_left (hst.trans htLeft), joinedPrice_left htLeft]
    exact price_monotoneOn hb hs ht hst
  by_cases hsRight : a + q ≤ s
  · rw [joinedPrice_right hsRight, joinedPrice_right (hsRight.trans hst)]
    exact price_monotoneOn hb' hs ht hst
  have hsLeft := le_of_not_ge hsRight
  have htRight := le_of_not_ge htLeft
  have hseam : a + q ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le hs hsLeft
  rw [joinedPrice_left hsLeft, joinedPrice_right htRight]
  calc
    price a b u s ≤ price a b u (a + q) :=
      price_monotoneOn hb hs hseam hsLeft
    _ = price (a + q) (b + u * q) v (a + q) := price_at_seam a b u q v
    _ ≤ price (a + q) (b + u * q) v t :=
      price_monotoneOn hb' hseam ht htRight

theorem next_lot_value_le {a b u q v : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hb : b ≤ u * a) (hu : u ≤ v) :
    b + u * q ≤ v * (a + q) := by
  calc
    b + u * q ≤ u * a + u * q := add_le_add_right hb _
    _ = u * (a + q) := by ring
    _ ≤ v * (a + q) := mul_le_mul_of_nonneg_right hu (add_nonneg ha hq)

lemma fixed_point_unique {F D : ℝ → ℝ} (hF : MonotoneOn F (Set.Ioi 0))
    (hD : Antitone D) {P Q : ℝ} (hP : 0 < D P) (hQ : 0 < D Q)
    (hFP : P = F (D P)) (hFQ : Q = F (D Q)) : P = Q := by
  apply le_antisymm
  · by_contra! h
    exact h.not_ge (hFP ▸ hFQ ▸ hF hP hQ (hD h.le))
  · by_contra! h
    exact h.not_ge (hFP ▸ hFQ ▸ hF hQ hP (hD h.le))

theorem segment_fixed_point_unique {a b u q : ℝ} (hb : b ≤ u * a)
    {D : ℝ → ℝ} (hD : Antitone D) {P Q : ℝ}
    (hP : D P ∈ segment a q) (hQ : D Q ∈ segment a q)
    (hFP : P = price a b u (D P)) (hFQ : Q = price a b u (D Q)) :
    P = Q :=
  fixed_point_unique (price_monotoneOn hb) hD hP.1 hQ.1 hFP hFQ

theorem adjacent_fixed_points_eq {a b u q v r : ℝ}
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hb : b ≤ u * a) (hu : u ≤ v)
    {D : ℝ → ℝ} (hD : Antitone D) {P Q : ℝ}
    (hP : D P ∈ segment a q) (hQ : D Q ∈ segment (a + q) r)
    (hFP : P = price a b u (D P))
    (hFQ : Q = price (a + q) (b + u * q) v (D Q)) : P = Q := by
  apply fixed_point_unique (joinedPrice_monotoneOn hb (next_lot_value_le ha hq hb hu))
    hD hP.1 hQ.1
  · rwa [joinedPrice_left hP.2.2]
  · rwa [joinedPrice_right hQ.2.1]

/-- Any finite quantity taken from the worst lot still leaves the average strictly
below its individual value when better retained production has a strict value gap. -/
theorem finite_append_below_worst {a b u x : ℝ} (hb : b < u * a)
    (hx : 0 < a + x) : average a b u x < u := by
  exact (div_lt_iff₀ hx).2 (by linarith)

/-- Demand beyond the seam takes exactly the excess from the last lot, up to its
available quantity `r`. -/
theorem append_for_larger_demand {a b u q v r t : ℝ}
    (hb : b + u * q < v * (a + q)) (ht : 0 < t)
    (hseam : a + q < t) (hcap : t ≤ a + q + r) :
    t - (a + q) ∈ Set.Ioc 0 r ∧
      joinedPrice a b u q v t = average (a + q) (b + u * q) v (t - (a + q)) ∧
      joinedPrice a b u q v t < v := by
  rw [joinedPrice_right hseam.le, price_eq_average]
  exact ⟨⟨sub_pos.mpr hseam, by linarith⟩, rfl,
    finite_append_below_worst hb (by linarith)⟩

/-- End-of-period stock includes unsold old stock and unsold new output. -/
def closingStock (oldStock output oldSold newSold : ℝ) : ℝ :=
  (oldStock - oldSold) + (output - newSold)

theorem inventory_balance {oldStock output oldSold newSold : ℝ}
    (ho : oldSold ≤ oldStock) (hn : newSold ≤ output) :
    0 ≤ closingStock oldStock output oldSold newSold ∧
      closingStock oldStock output oldSold newSold + (oldSold + newSold) =
        oldStock + output := by
  constructor
  · exact add_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr hn)
  · unfold closingStock
    ring

/-- Old units sell at `u`; newly produced units sell at the regulated average `p`. -/
def salesRevenue (u p oldSold newSold : ℝ) : ℝ :=
  u * oldSold + p * newSold

/-- Revenue on old sales contains their prior-period carrying value at unit value
`w`, plus the difference between sale proceeds and that carrying value. -/
theorem sales_revenue_decomposition (u p w oldSold newSold : ℝ) :
    salesRevenue u p oldSold newSold =
      w * oldSold + (u - w) * oldSold + p * newSold := by
  unfold salesRevenue
  ring

theorem lots_example :
    price 2 6 5 4 = 4 ∧ price 4 16 7 4 = 4 ∧ average 4 16 7 2 = 5 ∧
      closingStock 3 4 1 4 = 2 ∧ salesRevenue 5 (price 2 6 5 4) 1 4 = 21 ∧
      (2 : ℝ) * 1 = 2 ∧ (5 - 2 : ℝ) * 1 = 3 := by
  norm_num [price, average, closingStock, salesRevenue]

theorem seam_fixed_point_example :
    Antitone (fun P : ℝ => 8 - P) ∧
      (8 - 4 : ℝ) ∈ segment 2 2 ∧ (8 - 4 : ℝ) ∈ segment 4 2 ∧
      (4 : ℝ) = joinedPrice 2 6 5 2 7 (8 - 4) := by
  refine ⟨fun _ _ h => sub_le_sub_left h 8, ?_⟩
  norm_num [segment, joinedPrice]

end

end Praxis.Lots
