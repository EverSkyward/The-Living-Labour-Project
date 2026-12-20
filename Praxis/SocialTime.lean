import Praxis.Cooperation
import Praxis.Measure

/- Three scopes: the division of a working day, comparable pieces of one
    kind, and whole prospective sales. They need not have the same index.
   No price is used to construct a labour observation. -/
noncomputable section
namespace Praxis.SocialTime
open Finset

section Pay

-- B: equivalent of the wage incurred; N: normal reproduction requirement.
-- This comparison does not require either remainder to be positive.
theorem rate_order {L B N : ℝ} (hl : 0 < L) (hb : 0 < B) (hn : 0 < N) :
    (L - B) / B < (L - N) / N ↔ N < B := by
  rw [div_lt_div_iff₀ hb hn, sub_mul, sub_mul, mul_comm B N,
    sub_lt_sub_iff_right, mul_lt_mul_iff_right₀ hl]

-- H is the excess of selling price over value less the excess of non-wage
-- cost over transferred value. This is a criterion, not a way to infer H.
theorem same_pay {B p L L' H H' : ℝ} (hb : 0 < B)
    (a : p = L - B + H) (b : p = L' - B + H') :
    (L - B) / B = (L' - B) / B ↔ H = H' := by
  rw [div_left_inj' hb.ne']
  constructor <;> intro <;> linarith

variable {I : Type*} [Fintype I] (d : Social.Period I) (other wage : I → ℝ)

-- Audit the original two premises with n still denoting normal reproduction.
theorem payroll_test (hk : ∀ i, d.k i = other i + wage i) :
    Social.Admitted d ↔ (∑ i, d.X i) = ∑ i, Social.W d i ∧
      (∑ i, (wage i - d.n i)) = ∑ i, (d.c i - other i) := by
  have eq (i : I) : Social.gap d i = (wage i - d.n i) - (d.c i - other i) := by
    rw [Social.gap, hk]; ring
  rw [Social.test]
  simp_rw [eq, sum_sub_distrib, sub_eq_zero]

-- If deviations all have the same sign, cancellation is no longer available.
theorem premium_barrier (hk : ∀ i, d.k i = other i + wage i)
    (hc : (∑ i, d.c i) = ∑ i, other i) (hn : ∀ i, d.n i ≤ wage i)
    (h : Social.Admitted d) (i : I) : wage i = d.n i := by
  have e := ((payroll_test d other wage hk).mp h).2
  rw [sum_sub_distrib (f := d.c), hc, sub_self] at e
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.mpr (hn j))).mp e i (mem_univ i))

-- The same two accounts, including wage 4 at each site and the same new
-- labour, allow different normal requirements when opposite gaps offset.
def pair (n : Bool → ℝ) : Social.Period Bool :=
  ⟨fun _ => 4, n, fun _ => 8, fun _ => 8, fun _ => 12⟩

theorem offset_example :
    let a := pair (fun _ => 4)
    let b := pair (fun i => if i then 3 else 5)
    Social.Admitted a ∧ Social.Admitted b ∧
      Social.profit a = Social.profit b ∧ Social.M a true ≠ Social.M b true := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl, ?_⟩ <;>
    norm_num [Fintype.sum_bool, Social.profit, Social.W, Social.M, pair]

end Pay

section Pieces

-- Each index is one matched unit of a homogeneous use value. v records
-- independently assessed individual magnitudes, including transferred value.
-- This mean is a comparator. Its economic applicability is a separate issue.
variable {U : Type*} {s t : Finset U}

def mean (s : Finset U) (v : U → ℝ) := (∑ i ∈ s, v i) / s.card

theorem balance (hs : s.Nonempty) (v : U → ℝ) (m : ℝ) :
    mean s v = m ↔ (∑ i ∈ s, (v i - m)) = 0 := by
  have h : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  rw [mean, div_eq_iff h, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_eq_zero,
    mul_comm m]

-- Replacements and changes in the size of supply matter. Compare entrants
-- and exits with the OLD mean; matches are specified independently of price.
theorem change [DecidableEq U] (hs : s.Nonempty) (ht : t.Nonempty) (v w : U → ℝ) :
    (t.card : ℝ) * (mean t w - mean s v) =
      (∑ i ∈ s ∩ t, (w i - v i)) + (∑ i ∈ t \ s, (w i - mean s v)) -
        ∑ i ∈ s \ t, (v i - mean s v) := by
  have before := (balance hs v _).mp rfl
  rw [← sum_inter_add_sum_diff s t] at before
  have after : (t.card : ℝ) * (mean t w - mean s v) =
      ∑ i ∈ t, (w i - mean s v) := by
    have h : (t.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ht).ne'
    rw [mul_sub, mean, mul_div_cancel₀ _ h, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [after, ← sum_inter_add_sum_diff t s, inter_comm t s]
  simp only [sum_sub_distrib] at before ⊢
  linarith

-- Only one piece changed. The shift of the common comparator and the
-- change of this piece's distance below it are different quantities.
theorem one_piece [DecidableEq U] {j : U} (hj : j ∈ s) (v w : U → ℝ)
    (rest : ∀ i ∈ s, i ≠ j → v i = w i) :
    mean s v - mean s w = (v j - w j) / s.card ∧
      (mean s w - w j) - (mean s v - v j) = (v j - w j) - (v j - w j) / s.card := by
  have eq : (∑ i ∈ s.erase j, v i) = ∑ i ∈ s.erase j, w i := by
    refine sum_congr rfl fun i hi => ?_
    exact rest i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  have diff : mean s v - mean s w = (v j - w j) / s.card := by
    rw [mean, mean, ← sub_div, ← sum_erase_add _ v hj, ← sum_erase_add _ w hj, eq,
      add_sub_add_left_eq_sub]
  exact ⟨diff, by linarith⟩

end Pieces

section Offers

variable {I P : Type*} [Fintype I]
open Measure Cooperation

-- Menus need not be fixed across histories. Only their parts at the common
-- admissible total are visible when there is at least one surviving sale.
theorem moving_offers (d e : Social.Period I) (a b : Set (I → ℝ)) :
    salesOptions d a = salesOptions e b ↔
      (salesOptions d a = ∅ ∧ salesOptions e b = ∅) ∨
      ((∑ i, Social.W d i) = ∑ i, Social.W e i ∧
       (∑ i, Social.gap d i) = 0 ∧ (∑ i, Social.gap e i) = 0 ∧
       ∀ x : I → ℝ, (∑ i, x i) = ∑ i, Social.W d i → (x ∈ a ↔ x ∈ b)) := by
  constructor
  · intro same
    rcases Set.eq_empty_or_nonempty (salesOptions d a) with empty | ⟨x, hx⟩
    · exact Or.inl ⟨empty, same.symm.trans empty⟩
    obtain ⟨_, hd, gd⟩ := (sales_test d a x).mp hx
    obtain ⟨_, he, ge⟩ := (sales_test e b x).mp (same ▸ hx)
    refine Or.inr ⟨hd.symm.trans he, gd, ge, ?_⟩
    intro y hy
    have h : y ∈ salesOptions d a ↔ y ∈ salesOptions e b := by rw [same]
    simpa only [sales_test, hy, hd.symm.trans he, gd, ge, and_true] using h
  · rintro (⟨ha, hb⟩ | ⟨hw, gd, ge, same⟩)
    · exact ha.trans hb.symm
    · ext x
      by_cases hx : (∑ i, x i) = ∑ i, Social.W d i
      · rw [sales_test, sales_test, same x hx, hw, gd, ge]
      · simp only [sales_test, ← hw, hx, false_and, and_false]

-- A buyer conditions today's terms on the ability to start a later job.
-- Its labour does not enter today's production record. Each offer has one
-- specified test of available hands and assent; alternative terms need IDs.
def backed (menu : Set (I → ℝ)) (ways : Set (Way P))
    (hands assent : (I → ℝ) → Set P) : Set (I → ℝ) :=
  {x | x ∈ menu ∧ CanWith ways (hands x) (assent x)}

theorem gained_offer [DecidableEq P] (d : Social.Period I) (menu : Set (I → ℝ))
    (crew keys : Set P) (e : Episode P) (hands assent : (I → ℝ) → Set P) (x : I → ℝ) :
    x ∈ salesOptions d (backed menu (next crew keys e) hands assent) \
         salesOptions d (backed menu (manual crew keys) hands assent) ↔
      x ∈ menu ∧ (∑ i, x i) = ∑ i, Social.W d i ∧ (∑ i, Social.gap d i) = 0 ∧
      e.delivered ∧ keys ⊆ assent x ∧ ¬ crew ⊆ hands x ∧
      ∃ p ∈ e.operators, p ∈ hands x := by
  have old : CanWith (manual crew keys) (hands x) (assent x) ↔
      crew ⊆ hands x ∧ keys ⊆ assent x := by simp [CanWith, manual]
  rw [Set.mem_diff, sales_test, sales_test]
  simp only [backed, Set.mem_setOf_eq, next, withTool_iff, old]
  constructor
  · rintro ⟨⟨⟨hm, ho | ⟨hd, hk, hp⟩⟩, hw, hg⟩, no⟩
    · exact (no ⟨⟨hm, ho⟩, hw, hg⟩).elim
    · exact ⟨hm, hw, hg, hd, hk, fun hc => no ⟨⟨hm, hc, hk⟩, hw, hg⟩, hp⟩
  · rintro ⟨hm, hw, hg, hd, hk, hc, hp⟩
    exact ⟨⟨⟨hm, Or.inr ⟨hd, hk, hp⟩⟩, hw, hg⟩, fun h => hc h.1.2.1⟩

end Offers

section Alternative
variable {I : Type*} [Fintype I] (d : Social.Period I) (other wage : I → ℝ)

-- A separate test. Only the proposed second total changes: compare profit
-- with new labour less accrued wages. No assertion that this is always the
-- economic definition of surplus value. The original record stays available.
theorem wage_benchmark (hk : ∀ i, d.k i = other i + wage i) :
    ((∑ i, d.X i) = ∑ i, Social.W d i ∧
      (∑ i, Social.profit d i) = ∑ i, (d.l i - wage i)) ↔
    ((∑ i, d.X i) = ∑ i, Social.W d i ∧ (∑ i, d.c i) = ∑ i, other i) := by
  simp only [Social.W, Social.profit, hk, sum_add_distrib, sum_sub_distrib]
  constructor <;> rintro ⟨hp, h⟩ <;> exact ⟨hp, by linarith⟩

end Alternative

section Delivery

-- A schedule can meet a smaller order by retaining unused pieces.
-- A set contains jointly attainable quantities, not separate plant maxima.
def Covers (possible : Set ℕ) (orders : ℕ) : Prop :=
  ∃ q ∈ possible, orders ≤ q

def Needed (allWays without : Set ℕ) (orders : ℕ) : Prop :=
  Covers allWays orders ∧ ¬ Covers without orders

-- Demand under independently documented terms. The range can have holes.
-- Re-use of these two tests requires the SAME delivery possibilities.
theorem pivotal_range (allWays without demand : Set ℕ) {lo hi : ℕ}
    (hlo : IsLeast demand lo) (hhi : IsGreatest demand hi) :
    (∀ q ∈ demand, Needed allWays without q) ↔
      Covers allWays hi ∧ ¬ Covers without lo := by
  constructor
  · exact fun h => ⟨(h hi hhi.1).1, (h lo hlo.1).2⟩
  · rintro ⟨⟨s, hs, h⟩, no⟩ q hq
    refine ⟨⟨s, hs, (hhi.2 hq).trans h⟩, ?_⟩
    rintro ⟨t, ht, hqt⟩
    exact no ⟨t, ht, (hlo.2 hq).trans hqt⟩

-- Each new alternative is a complete replacement schedule with one
-- outstanding operation. Personnel are those still free IN THAT schedule.
open Cooperation
variable {P A : Type*}

def schedules (ways : Set (Way P)) (qty : A → ℕ) (hands assent : A → Set P) : Set ℕ :=
  {q | ∃ a, qty a = q ∧ CanWith ways (hands a) (assent a)}

-- An old route using the disputed lot survives. When does it cease
-- to be indispensable, rather than the order becoming impossible?
theorem replaced_lot [DecidableEq P] {allWays moreWays : Set ℕ} (kept : allWays ⊆ moreWays)
    (crew keys : Set P) (e : Episode P) (qty : A → ℕ) (hands assent : A → Set P)
    {n : ℕ} (old : Needed allWays (schedules (manual crew keys) qty hands assent) n) :
    ¬ Needed moreWays (schedules (next crew keys e) qty hands assent) n ↔
      e.delivered ∧ ∃ a, n ≤ qty a ∧ keys ⊆ assent a ∧ ¬ crew ⊆ hands a ∧
        ∃ p ∈ e.operators, p ∈ hands a := by
  obtain ⟨⟨q, hq, hn⟩, no⟩ := old
  have still : Covers moreWays n := ⟨q, kept hq, hn⟩
  simp only [Needed, still, true_and, not_not]
  constructor
  · rintro ⟨r, ⟨a, rfl, ha⟩, hr⟩
    rcases (withTool_iff _ _ _ _ _).mp ha with prev | ⟨hd, hk, hp⟩
    · exact (no ⟨_, ⟨a, rfl, prev⟩, hr⟩).elim
    · refine ⟨hd, a, hr, hk, ?_, hp⟩
      intro hc
      exact no ⟨_, ⟨a, rfl, by simp [CanWith, manual, hc, hk]⟩, hr⟩
  · rintro ⟨hd, a, hr, hk, _, hp⟩
    exact ⟨_, ⟨a, rfl, (withTool_iff _ _ _ _ _).mpr (Or.inr ⟨hd, hk, hp⟩)⟩, hr⟩

end Delivery

-- One physical lot cannot be committed to the shop and handed over to a
-- buyer as well. Each offer is independently executable; its net proceeds
-- must be available before the next shift's payment deadline. A plan lists
-- actual reserved lots, not a recipe for producing a quantity of output.
theorem reserve_and_sell {J : Type*} [DecidableEq J] (offers : Finset J)
    (plans : Set (Finset J)) (net : J → ℝ) (shortfall : ℝ)
    (hn : ∀ j ∈ offers, 0 ≤ net j) :
    (∃ keep ∈ plans, ∃ sold ⊆ offers, Disjoint sold keep ∧ shortfall ≤ ∑ j ∈ sold, net j) ↔
    ∃ keep ∈ plans, shortfall ≤ ∑ j ∈ offers \ keep, net j := by
  constructor
  · rintro ⟨keep, hp, sold, hs, hd, h⟩
    refine ⟨keep, hp, h.trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)⟩
    · exact fun j hj => mem_sdiff.mpr ⟨hs hj, disjoint_left.mp hd hj⟩
    · exact fun j hj _ => hn j (mem_sdiff.mp hj).1
  · rintro ⟨keep, hp, h⟩
    refine ⟨keep, hp, offers \ keep, sdiff_subset, disjoint_left.mpr ?_, h⟩
    exact fun j hj => (mem_sdiff.mp hj).2

-- Matched histories for subsets of a finite collection of distinct orders.
-- T includes any work still needed without orders (e.g. safe shutdown).
-- This tests a proposed attribution of *differences*, not commodity values.
theorem separate_orders {J : Type*} [DecidableEq J] (jobs : Finset J) (T : Finset J → ℝ) :
    (∀ s ⊆ jobs, ∀ j ∈ jobs, j ∉ s →
      T (insert j s) - T s = T {j} - T ∅) ↔
    ∀ s ⊆ jobs, T s - T ∅ = ∑ j ∈ s, (T {j} - T ∅) := by
  constructor
  · intro h s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      intro hsub
      obtain ⟨hm, hs⟩ := insert_subset_iff.mp hsub
      rw [sum_insert hj, ← ih hs]
      linarith [h s hs j hm hj]
  · intro h s hs j hm hj
    have h' := h (insert j s) (insert_subset_iff.mpr ⟨hm, hs⟩)
    rw [sum_insert hj, ← h s hs] at h'
    linarith

-- One delivery, unchanged preparation and travel. The rider arrives δ
-- later. Pickup needs both the rider and the meal. This isolates the
-- time spent waiting at the shop, not the time at the rider's disposal.
theorem later_arrival (arrival ready δ : ℝ) (hδ : 0 ≤ δ) :
    let wait := max (ready - arrival) 0
    wait - max (ready - (arrival + δ)) 0 = min δ wait ∧
      max (arrival + δ) ready - max arrival ready = δ - min δ wait := by
  dsimp only
  rcases le_total ready arrival with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),
        max_eq_right (show ready - (arrival + δ) ≤ 0 by linarith),
        max_eq_left (show ready ≤ arrival + δ by linarith), max_eq_left h, min_eq_right hδ]
    constructor <;> linarith
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right h]
    rcases le_total (arrival + δ) ready with ha | ha
    · rw [max_eq_left (sub_nonneg.mpr ha), max_eq_right ha,
          min_eq_left (show δ ≤ ready - arrival by linarith)]
      constructor <;> linarith
    · rw [max_eq_right (sub_nonpos.mpr ha), max_eq_left ha,
          min_eq_right (show ready - arrival ≤ δ by linarith)]
      constructor <;> linarith

-- Times are relative to the former departure. In the new schedule a
-- continuous block b immediately before departure may still be tied up.
-- With no information on b beyond its bounds, the interval is sharp.
theorem released_range (arrival ready δ trip gain : ℝ) (hδ : 0 ≤ δ) :
    let saved := min δ (max (ready - arrival) 0)
    (∃ b : ℝ, 0 ≤ b ∧ b ≤ δ ∧
      (max arrival ready + trip) - (max (arrival + δ) ready + trip - (δ - b)) = gain) ↔
      saved - δ ≤ gain ∧ gain ≤ saved := by
  have h := (later_arrival arrival ready δ hδ).2
  dsimp only
  constructor
  · rintro ⟨b, hb, hb', he⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    refine ⟨min δ (max (ready - arrival) 0) - gain, ?_, ?_, ?_⟩ <;> linarith

end Praxis.SocialTime
