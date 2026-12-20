import Praxis.SocialTime
import Praxis.When
import Praxis.Workweek

/- The index identifies independently delimited spells, not invoices. A
   threshold can be the normal requirement or the equivalent of wages
   incurred for a spell. Both are in the same units as new social labour. -/
noncomputable section
namespace Praxis.Division
open Finset

def above (l b : ℝ) := max (l - b) 0
def shortfall (l b : ℝ) := max (b - l) 0

theorem portions (l b : ℝ) :
    min l b + above l b = l ∧ min l b + shortfall l b = b := by
  unfold above shortfall
  rcases le_total l b with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    constructor <;> linarith
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    constructor <;> linarith

-- Lowering the threshold need not change the positive amount by the
-- whole cut. Part or all of the cut can instead reduce a shortfall.
theorem cut {l b n : ℝ} (h : b ≤ n) :
    above l b - above l n = min (n - b) (above l b) := by
  unfold above
  rcases le_total l n with lo | hi
  · rw [max_eq_right (sub_nonpos.mpr lo), sub_zero,
      min_eq_right (max_le (by linarith) (sub_nonneg.mpr h))]
  · rw [max_eq_left (sub_nonneg.mpr hi), max_eq_left (sub_nonneg.mpr (h.trans hi)),
      min_eq_left (by linarith)]
    ring

variable {I : Type*} [Fintype I]

-- The same non-linear operation as in the weekly threshold calculation.
-- Apply it to individual signed balances at zero, not to clock hours.
theorem pool_gap (l b : I → ℝ) :
    (∑ i, above (l i) (b i)) - above (∑ i, l i) (∑ i, b i) =
      min (∑ i, above (l i) (b i)) (∑ i, shortfall (l i) (b i)) := by
  simpa [Workweek.over, above, shortfall, sum_sub_distrib] using
    Workweek.pool_gap (fun i => l i - b i) 0

theorem pool_exact (l b : I → ℝ) :
    (∑ i, above (l i) (b i)) = above (∑ i, l i) (∑ i, b i) ↔
      (∀ i, l i ≤ b i) ∨ (∀ i, b i ≤ l i) := by
  simpa [Workweek.over, above, sum_sub_distrib] using
    Workweek.pool_exact (fun i => l i - b i) 0

-- Arbitrary intermediate grouping (e.g. workers by establishment).
-- Opposite signs in DIFFERENT groups do not suffice for a loss here.
theorem group_exact {J : Type*} [Fintype J] [DecidableEq J] (g : I → J) (l b : I → ℝ) :
    (∑ i, above (l i) (b i)) =
      (∑ j, above (∑ i with g i = j, l i) (∑ i with g i = j, b i)) ↔
    ∀ j, (∀ i, g i = j → l i ≤ b i) ∨ (∀ i, g i = j → b i ≤ l i) := by
  have local_gap (j : J) :
      0 ≤ (∑ i with g i = j, above (l i) (b i)) -
        above (∑ i with g i = j, l i) (∑ i with g i = j, b i) := by
    let s := univ.filter (fun i => g i = j)
    have h := pool_gap (fun i : s => l i) (fun i : s => b i)
    rw [← Finset.sum_attach s, ← Finset.sum_attach s l, ← Finset.sum_attach s b]
    change 0 ≤ (∑ i : s, above (l i) (b i)) - above (∑ i : s, l i) (∑ i : s, b i)
    rw [h]
    exact le_min (sum_nonneg fun _ _ => le_max_right _ _)
      (sum_nonneg fun _ _ => le_max_right _ _)
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := g) (fun i _ => mem_univ (g i)),
    ← sub_eq_zero, ← sum_sub_distrib, sum_eq_zero_iff_of_nonneg (fun j _ => local_gap j)]
  simp only [mem_univ, forall_const, sub_eq_zero]
  refine forall_congr' fun j => ?_
  let s := univ.filter (fun i => g i = j)
  rw [← Finset.sum_attach s, ← Finset.sum_attach s l, ← Finset.sum_attach s b]
  simpa [s, Subtype.forall] using pool_exact (fun i : s => l i) (fun i : s => b i)

def gross (l b : I → ℝ) := ∑ i, above (l i) (b i)
def deficit (l b : I → ℝ) := ∑ i, shortfall (l i) (b i)

theorem balance (l b : I → ℝ) :
    gross l b = (∑ i, (l i - b i)) + deficit l b := by
  rw [gross, deficit, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨ha, hb⟩ := portions (l i) (b i)
  linarith

theorem no_deficit (l b : I → ℝ) : deficit l b = 0 ↔ ∀ i, b i ≤ l i := by
  unfold deficit shortfall
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)]
  simp

-- Work is entered once. The final threshold is fixed for the whole
-- spell; ordering the two equivalent portions does not date them.
theorem from_events {l b : I → ℝ} (work : I → ℕ → ℝ) (stop : I → ℕ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, When.done (work i) (stop i) = l i) :
    (∑ i, ∑ t ∈ range (stop i), When.increment (b i) (work i) t) = gross l b := by
  refine sum_congr rfl fun i _ => ?_
  rw [When.telescope (hb i), When.beyond, hw, above]

variable (d : Social.Period I)

theorem normal_bridge (h : Social.Admitted d) :
    gross d.l d.n = (∑ i, Social.profit d i) + deficit d.l d.n ∧
    (gross d.l d.n = (∑ i, Social.profit d i) ↔ ∀ i, d.n i ≤ d.l i) := by
  rw [balance, h.profit]
  simp [Social.M, no_deficit]

-- Separate cost components, without overwriting normal requirements.
-- A wage incurred is not necessarily cash disbursed by the cutoff.
structure Charges {I : Type*} (d : Social.Period I) where
  wage : I → ℝ
  other : I → ℝ
  split : ∀ i, d.k i = other i + wage i

variable (a : Charges d)

def Net : Prop :=
  (∑ i, d.X i) = ∑ i, Social.W d i ∧
  (∑ i, Social.profit d i) = ∑ i, (d.l i - a.wage i)

theorem net_test : Net d a ↔
    (∑ i, d.X i) = ∑ i, Social.W d i ∧ (∑ i, d.c i) = ∑ i, a.other i :=
  SocialTime.wage_benchmark d a.other a.wage a.split

theorem net_bridge (h : Net d a) :
    gross d.l a.wage = (∑ i, Social.profit d i) + deficit d.l a.wage ∧
    (gross d.l a.wage = (∑ i, Social.profit d i) ↔ ∀ i, a.wage i ≤ d.l i) := by
  rw [balance, h.2]
  simp [no_deficit]

-- Sales and personnel books need not have the same index. Align only
-- their independently checked totals; do not assign a worker to a lot.
theorem across_books {J : Type*} [Fintype J] (l b : J → ℝ) (h : Net d a)
    (labour : ∑ j, l j = ∑ i, d.l i) (wages : ∑ j, b j = ∑ i, a.wage i) :
    gross l b = (∑ i, Social.profit d i) + deficit l b ∧
      (gross l b = (∑ i, Social.profit d i) ↔ ∀ j, b j ≤ l j) := by
  rw [balance, h.2, sum_sub_distrib, sum_sub_distrib, labour, wages]
  simp [no_deficit]

-- Agreement at the aggregate level does not identify individual wages.
theorem normal_test (h : Net d a) :
    Social.Admitted d ↔ (∑ i, a.wage i) = ∑ i, d.n i := by
  rw [SocialTime.payroll_test d a.other a.wage a.split, and_iff_right h.1,
    sum_sub_distrib, sum_sub_distrib, ((net_test d a).mp h).2, sub_self, sub_eq_zero]

-- If instead total profit is to equal the sum of positive portions,
-- the first premise forces a different restriction on non-wage costs.
theorem gross_test (hp : (∑ i, d.X i) = ∑ i, Social.W d i) :
    (∑ i, Social.profit d i) = gross d.l a.wage ↔
      (∑ i, d.c i) - (∑ i, a.other i) = deficit d.l a.wage := by
  rw [balance]
  simp only [Social.profit, a.split, sum_sub_distrib, sum_add_distrib, hp, Social.W]
  constructor <;> intro <;> linarith

-- Same observed production, labour requirements, total costs and sales.
-- Permute the two wage charges and offset them in the other costs.
private def stopped : Social.Period Bool :=
  ⟨fun _ => 4, fun _ => 4, fun i => if i then 8 else 2, fun _ => 8, fun _ => 9⟩

theorem hidden_division :
    ∃ (p : Social.Period Bool) (a b c : Charges p),
      Social.Admitted p ∧ Net p a ∧ Net p b ∧ Net p c ∧
      a.wage = p.n ∧ (∀ i, b.wage i = c.wage (!i)) ∧
      (∀ i, Social.profit p i / 8 = 1 / 8) ∧
      gross p.l a.wage = 4 ∧ deficit p.l a.wage = 2 ∧
      gross p.l b.wage = 2 ∧ gross p.l c.wage = 6 := by
  refine ⟨stopped, ⟨stopped.n, stopped.c, fun _ => by norm_num [stopped]⟩,
    ⟨fun i => if i then 6 else 2, fun i => if i then 2 else 6,
      fun i => by cases i <;> norm_num [stopped]⟩,
    ⟨fun i => if i then 2 else 6, fun i => if i then 6 else 2,
      fun i => by cases i <;> norm_num [stopped]⟩, ?_⟩
  norm_num [Social.test, Net, Social.W, Social.profit, Social.gap, gross, deficit,
    above, shortfall, stopped, Fintype.sum_bool, Bool.forall_bool, max_def]

-- One fixed Return with positive denominators. At zero profit the
-- two rates agree even if the necessary portions are not identified.
theorem account_rate {f g : Measure.Formation} {r : Measure.Return}
    (hf : Measure.First f r) (hg : Measure.First g r) :
    Measure.exploitation f = Measure.exploitation g ↔
      Measure.profit r = 0 ∨ f.necessary = g.necessary := by
  rw [Measure.exploitation, Measure.exploitation, ← Measure.same_amount hf,
    ← Measure.same_amount hg, div_eq_div_iff hf.1.ne' hg.1.ne', mul_eq_mul_left_iff]
  tauto

-- Construct a witness within the given bounds, not an estimate of
-- anyone's work. No additional individual restrictions are imposed.
omit [Fintype I] in
private theorem fill_below (s : Finset I) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    {x : ℝ} (hx : 0 ≤ x) (cap : x ≤ ∑ i ∈ s, b i) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ b i) ∧ (∑ i ∈ s, u i) = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [sum_empty] at cap
    exact ⟨fun _ => 0, fun i => ⟨le_rfl, hb i⟩, (sum_empty).trans (le_antisymm hx cap)⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at cap
    obtain ⟨u, hu, eq⟩ := ih (x := above x (b i)) (le_max_right _ _)
      (max_le (by linarith) (sum_nonneg fun j _ => hb j))
    refine ⟨fun j => if j = i then min x (b i) else u j, fun j => ?_, ?_⟩
    · by_cases h : j = i
      · subst j
        simp only [if_true]
        exact ⟨le_min hx (hb i), min_le_right _ _⟩
      · simpa only [if_neg h] using hu j
    · rw [sum_insert hi, if_pos rfl]
      have rest : (∑ j ∈ s, if j = i then min x (b i) else u j) = ∑ j ∈ s, u j :=
        sum_congr rfl fun j hj => if_neg (ne_of_mem_of_not_mem hj hi)
      rw [rest, eq]
      exact (portions x (b i)).1

-- Exact information left by ONE labour total and separate thresholds.
-- The right endpoint allows zero work on every spell except a cheapest
-- one. Evidence on shifts or capacities can make this range smaller.
theorem gross_range {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) (k : I) (least : ∀ i, b k ≤ b i)
    {L S : ℝ} (hL : 0 ≤ L) :
    (∃ l : I → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i) = L ∧ gross l b = S) ↔
      above L (∑ i, b i) ≤ S ∧ S ≤ above L (b k) := by
  classical
  constructor
  · rintro ⟨l, hl, rfl, rfl⟩
    constructor
    · exact sub_nonneg.mp ((pool_gap l b).symm ▸
        (le_min (sum_nonneg fun _ _ => le_max_right _ _)
          (sum_nonneg fun _ _ => le_max_right _ _)))
    · by_cases all : ∀ i, l i ≤ b i
      · have zero : gross l b = 0 := sum_eq_zero fun i _ => max_eq_right (sub_nonpos.mpr (all i))
        rw [zero]
        exact le_max_right _ _
      obtain ⟨i, hi⟩ := not_forall.mp all
      have covered : b k ≤ ∑ j, min (l j) (b j) :=
        (least i).trans ((min_eq_right (le_of_not_ge hi)).ge.trans
          (single_le_sum (f := fun j => min (l j) (b j))
            (fun j _ => le_min (hl j) (hb j)) (mem_univ i)))
      have total := sum_congr (s₁ := univ) rfl (fun j _ => (portions (l j) (b j)).1)
      rw [sum_add_distrib] at total
      exact le_max_of_le_left (by unfold gross; linarith)
  · rintro ⟨low, high⟩
    have hs := (le_max_right _ _).trans low
    have below := (le_max_left _ _).trans low
    have full := sum_erase_add univ b (mem_univ k)
    have cap : above L (b k) - S ≤ ∑ i ∈ univ.erase k, b i := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (add_nonneg (sum_nonneg fun i _ => hb i) hs)
    obtain ⟨u, hu, eq⟩ := fill_below _ hb (sub_nonneg.mpr high) cap
    let l := fun i => if i = k then min L (b k) + S else u i
    have at_k : l k = min L (b k) + S := if_pos rfl
    have rest (i) (hi : i ∈ univ.erase k) : l i = u i := if_neg (mem_erase.mp hi).1
    refine ⟨l, fun i => ?_, ?_, ?_⟩
    · exact iteInduction (fun _ => add_nonneg (le_min hL (hb k)) hs) (fun _ => (hu i).1)
    · rw [← sum_erase_add _ l (mem_univ k), sum_congr rfl rest, eq, at_k]
      linarith [(portions L (b k)).1]
    · rw [gross, ← sum_erase_add _ _ (mem_univ k), sum_eq_zero (fun i hi => by
        rw [rest i hi]; exact max_eq_right (sub_nonpos.mpr (hu i).2)), zero_add, at_k]
      unfold above at high ⊢
      rcases le_total (b k) L with h | h
      · rw [min_eq_right h, add_sub_cancel_left, max_eq_left hs]
      · rw [max_eq_right (sub_nonpos.mpr h)] at high
        rw [← le_antisymm hs high, add_zero, max_eq_right (sub_nonpos.mpr (min_le_right _ _))]

end Praxis.Division
