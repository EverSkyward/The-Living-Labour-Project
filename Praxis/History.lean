import Praxis.Basic
import Mathlib.Topology.Compactness.Compact

/- One coordinate per *observed history*, not per completed future.
   A test can be a legal rule, a physical shortage, a payment deadline or
   a restriction shared between several histories. No numerical objective. -/
noncomputable section
namespace Praxis.History
open Set
variable {H J : Type*} {A : H → Type*} [∀ h, TopologicalSpace (A h)]
  [∀ h, CompactSpace (A h)]

theorem joint {C : J → Set (∀ h, A h)} (hc : ∀ j, IsClosed (C j)) :
    (∃ x, ∀ j, x ∈ C j) ↔ (∀ F : Finset J, ∃ x, ∀ j ∈ F, x ∈ C j) := by
  constructor
  · rintro ⟨x,h⟩ F
    exact ⟨x,fun j _ => h j⟩
  · intro h
    have hf (F : Finset J) : (univ ∩ ⋂ j ∈ F, C j).Nonempty := by
      obtain ⟨x,hx⟩ := h F
      exact ⟨x,mem_univ _,mem_iInter₂.mpr hx⟩
    obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty C hc hf
    exact ⟨x,mem_iInter.mp hx⟩

-- Finite precision is enough; the same plan must meet all tests in a sample.
theorem approximate {g : J → (∀ h, A h) → ℝ} (hc : ∀ j, Continuous (g j)) :
    (∃ x, ∀ j, g j x ≤ 0) ↔
      ∀ F : Finset J, ∀ ε : ℝ, 0 < ε → ∃ x, ∀ j ∈ F, g j x ≤ ε := by
  classical
  constructor
  · rintro ⟨x,h⟩ F _ he
    exact ⟨x,fun j _ => (h j).trans he.le⟩
  · intro ha
    let B := J × {e : ℝ // 0 < e}
    let C (b : B) := {x | g b.1 x ≤ b.2.val}
    have hc' (b : B) : IsClosed (C b) := isClosed_le (hc b.1) continuous_const
    have hf (F : Finset B) : ∃ x, ∀ b ∈ F, x ∈ C b := by
      by_cases hn : F.Nonempty
      · obtain ⟨b,hb,hm⟩ := Finset.exists_min_image F (fun z => z.2.val) hn
        obtain ⟨x,hx⟩ := ha (F.image Prod.fst) b.2.val b.2.property
        exact ⟨x,fun a ha => (hx a.1 (Finset.mem_image_of_mem _ ha)).trans (hm a ha)⟩
      · obtain ⟨x,_⟩ := ha ∅ 1 one_pos
        exact ⟨x,fun a h => (hn ⟨a,h⟩).elim⟩
    obtain ⟨x,hx⟩ := (joint hc').2 hf
    refine ⟨x,fun j => ?_⟩
    by_contra! h
    have he : g j x ≤ g j x/2 := hx ⟨j,⟨_,half_pos h⟩⟩
    linarith

theorem finite_obstruction {g : J → (∀ h, A h) → ℝ} (hc : ∀ j, Continuous (g j))
    (hi : ¬ ∃ x, ∀ j, g j x ≤ 0) :
    ∃ F : Finset J, ∃ ε : ℝ, 0 < ε ∧ ∀ x, ∃ j ∈ F, ε < g j x := by
  rw [approximate hc] at hi
  push_neg at hi
  exact hi

-- Time-homogeneous policies are not assumed. `N` can extend arbitrarily far;
-- each horizon includes *all* histories and all tests up to that date.
theorem horizons {C : J → Set (∀ h, A h)} (hc : ∀ j, IsClosed (C j)) (date : J → ℕ) :
    (∃ x, ∀ j, x ∈ C j) ↔ ∀ N, ∃ x, ∀ j, date j ≤ N → x ∈ C j := by
  constructor
  · rintro ⟨x,hx⟩ _
    exact ⟨x,fun j _ => hx j⟩
  · intro hh
    apply (joint hc).mpr
    intro F
    obtain ⟨x,hx⟩ := hh (F.sup date)
    exact ⟨x,fun j hj => hx j (Finset.le_sup hj)⟩

theorem foresight_error :
    (∀ shock : Bool, ∃ order : Bool, order = shock) ∧
    ¬ ∃ order : Bool, ∀ shock : Bool, order = shock := by
  refine ⟨fun b => ⟨b,rfl⟩,?_⟩
  rintro ⟨b,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

-- Removing the closed lower bound permits survival to disappear in the limit.
theorem strict_survival_fails :
    (∀ N : ℕ, ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ ∀ n : ℕ, n ≤ N → n*x ≤ 1) ∧
    ¬ ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ ∀ n : ℕ, n*x ≤ 1 := by
  constructor
  · intro N
    have hn : 0 < (N : ℝ) + 1 := by positivity
    refine ⟨1/(N+1:ℝ),by positivity, (div_le_iff₀ hn).mpr (by simp),fun n he => ?_⟩
    rw [← mul_div_assoc,div_le_iff₀ hn]
    have : (n:ℝ) ≤ N := by exact_mod_cast he
    linarith
  · rintro ⟨x,hx,_,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (1/x)
    exact not_lt.mpr (h n) ((div_lt_iff₀ hx).mp hn)

end Praxis.History
