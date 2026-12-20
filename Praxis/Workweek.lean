import Praxis.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum

/- One weekly threshold per worker. Hours must first be covered by the
   same rule. Monetary headroom and eligibility are observed before a
   shift is filled; neither is a preference or a labour-value measure. -/
noncomputable section
namespace Praxis.Workweek
open Finset

def over (b h : ℝ) : ℝ := max (h - b) 0

variable {I : Type*} [Fintype I]

-- Pooling before applying the threshold cancels precisely the smaller
-- of the two totals on opposite sides of the threshold.
theorem pool_gap (h : I → ℝ) (b : ℝ) :
    (∑ i, over b (h i)) - over (Fintype.card I * b) (∑ i, h i) =
      min (∑ i, over b (h i)) (∑ i, over (h i) b) := by
  have split (i : I) : over b (h i) - over (h i) b = h i - b := by
    unfold over
    rcases le_total b (h i) with hi | hi
    · rw [max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hi), sub_zero]
    · rw [max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hi)]
      ring
  have total := sum_congr (s₁ := univ) rfl (fun i _ => split i)
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at total
  rw [show over (Fintype.card I * b) (∑ i, h i) =
    max ((∑ i, h i) - Fintype.card I * b) 0 from rfl, ← total]
  rcases le_total (∑ i, over b (h i)) (∑ i, over (h i) b) with le | le
  · rw [max_eq_right (sub_nonpos.mpr le), sub_zero, min_eq_left le]
  · rw [max_eq_left (sub_nonneg.mpr le), min_eq_right le]
    ring

theorem pool_exact (h : I → ℝ) (b : ℝ) :
    (∑ i, over b (h i)) = over (Fintype.card I * b) (∑ i, h i) ↔
      (∀ i, h i ≤ b) ∨ (∀ i, b ≤ h i) := by
  have zero (x y : I → ℝ) : (∑ i, over (x i) (y i)) = 0 ↔ ∀ i, y i ≤ x i := by
    unfold over
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => le_max_right (y i - x i) 0)]
    simp
  rw [← sub_eq_zero, pool_gap, ← zero (fun _ => b) h, ← zero h (fun _ => b)]
  have pos (x y : I → ℝ) : 0 ≤ ∑ i, over (x i) (y i) :=
    sum_nonneg (fun _ _ => le_max_right _ _)
  rcases le_total (∑ i, over b (h i)) (∑ i, over (h i) b) with le | le
  · rw [min_eq_left le]
    exact ⟨Or.inl, fun e => e.elim id (fun a => le_antisymm (le.trans a.le) (pos _ _))⟩
  · rw [min_eq_right le]
    exact ⟨Or.inr, fun e => e.elim (fun a => le_antisymm (le.trans a.le) (pos _ _)) id⟩

-- x hours must be worked by one person. The budget above straight pay
-- covers less than a full shift's premium. h can already exceed b.
theorem shift_fits {h b x w f : ℝ} (hw : 0 < w) (lo : 0 ≤ f) (hi : f < w / 2 * x) :
    w * x + w / 2 * (over b (h + x) - over b h) ≤ w * x + f ↔
      w / 2 * (h + x - b) ≤ f := by
  rw [add_le_add_iff_left]
  have pw : 0 < w / 2 := by positivity
  unfold over
  rcases le_total h b with hb | hb
  · rw [max_eq_right (sub_nonpos.mpr hb), sub_zero, mul_max_of_nonneg _ _ pw.le,
      mul_zero, max_le_iff, and_iff_left lo]
  · have hx := pos_of_mul_pos_right (lo.trans_lt hi) pw.le
    rw [max_eq_left (by linarith : 0 ≤ h + x - b), max_eq_left (sub_nonneg.mpr hb),
      show h + x - b - (h - b) = x by ring]
    exact iff_of_false hi.not_ge
      (hi.trans_le (mul_le_mul_of_nonneg_left (by linarith) pw.le)).not_ge

-- Simultaneous posts, one person per post and at most one post per
-- person. Outside candidates can differ by post. 'outside' includes
-- everyone whose assignment counts as a new hire.
theorem hiring_limit {P : Type*} [DecidableEq P] (eligible : I → Finset P)
    (outside : Finset P) (k : ℕ) :
    (∃ f : I → P, Function.Injective f ∧ (∀ i, f i ∈ eligible i) ∧
      ((univ.image f) ∩ outside).card ≤ k) ↔
    ∀ s : Finset I, s.card ≤ (s.biUnion eligible).card ∧
      s.card ≤ (s.biUnion eligible \ outside).card + k := by
  constructor
  · rintro ⟨f, hf, ok, budget⟩ s
    have sub : s.image f ⊆ s.biUnion eligible := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact mem_biUnion.mpr ⟨i, hi, ok i⟩
    rw [← card_image_of_injective s hf]
    refine ⟨card_le_card sub, ?_⟩
    have old := card_le_card (sdiff_subset_sdiff sub (Subset.refl outside))
    have fresh : (s.image f ∩ outside).card ≤ k :=
      (card_le_card (inter_subset_inter (image_subset_image (subset_univ s))
        (Subset.refl outside))).trans budget
    exact (card_sdiff_add_card_inter (s.image f) outside).symm.le.trans (Nat.add_le_add old fresh)
  · intro enough
    -- Reserve unused outsiders with bookkeeping slots. Any group that
    -- includes a slot has access to every outsider exactly once.
    let R := Fin (outside.card - k)
    let options : I ⊕ R → Finset P := Sum.elim eligible (fun _ => outside)
    have hall (s : Finset (I ⊕ R)) : s.card ≤ (s.biUnion options).card := by
      have left : s.toLeft.biUnion eligible ⊆ s.biUnion options := by
        intro p hp
        obtain ⟨i, hi, hip⟩ := mem_biUnion.mp hp
        exact mem_biUnion.mpr ⟨.inl i, mem_toLeft.mp hi, hip⟩
      have split := card_toLeft_add_card_toRight (u := s)
      obtain ⟨all, old⟩ := enough s.toLeft
      by_cases empty : s.toRight = ∅
      · rw [empty, card_empty, add_zero] at split
        exact split ▸ all.trans (card_le_card left)
      obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr empty
      have right : outside ⊆ s.biUnion options :=
        fun _ hp => mem_biUnion.mpr ⟨.inr j, mem_toRight.mp hj, hp⟩
      have extra : s.toRight.card ≤ outside.card - k := by
        simpa [R] using card_le_univ s.toRight
      have positive := card_pos.mpr (show s.toRight.Nonempty from ⟨j, hj⟩)
      have inc : s.toLeft.biUnion eligible \ outside ⊆ s.biUnion options :=
        sdiff_subset.trans left
      have bound := card_le_card (union_subset inc right)
      rw [card_union_of_disjoint sdiff_disjoint] at bound
      omega
    obtain ⟨g, hg, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).mp hall
    let f : I → P := fun i => g (.inl i)
    let reserved : R → P := fun j => g (.inr j)
    refine ⟨f, hg.comp Sum.inl_injective, fun i => ok (.inl i), ?_⟩
    have unused : univ.image reserved ⊆ outside \ univ.image f := by
      intro p hp
      obtain ⟨j, _, rfl⟩ := mem_image.mp hp
      refine mem_sdiff.mpr ⟨ok (.inr j), ?_⟩
      intro used
      obtain ⟨i, _, e⟩ := mem_image.mp used
      exact Sum.inl_ne_inr (hg e)
    have count := card_le_card unused
    rw [card_image_of_injective _ (show Function.Injective reserved from
      hg.comp Sum.inr_injective), card_univ, show Fintype.card R = outside.card - k from
        Fintype.card_fin _] at count
    rw [inter_comm]
    have := card_sdiff_add_card_inter outside (univ.image f)
    omega

end Praxis.Workweek
