import Praxis.Cooperation

/- R indexes the distinct, available methods for one task. Keep the index
   through changes of rights; take the set of role lists only to query
   today's feasibility. No method is created by adding a signatory. -/
namespace Praxis.Methods
open Cooperation
variable {R P : Type*}

-- votes r contains just the additional assents actually required for r.
def grant (roles : R → Way P) (votes : R → Set P) (r : R) : Way P :=
  ⟨(roles r).hands, (roles r).release ∪ votes r⟩

theorem consecutive (roles : R → Way P) (a b : R → Set P) :
    grant (grant roles a) b = grant roles (fun r => a r ∪ b r) := by
  funext r
  simp only [grant, Set.union_assoc]

-- Can the coverage of a clause be decided from the two columns alone?
theorem expressible (roles : R → Way P) (scope : R → Prop) :
    (∃ covers : Way P → Prop, ∀ r, covers (roles r) ↔ scope r) ↔
    ∀ r s, roles r = roles s → (scope r ↔ scope s) := by
  constructor
  · rintro ⟨covers, h⟩ r s same
    rw [← h r, ← h s, same]
  · intro h
    refine ⟨fun w => ∃ s, roles s = w ∧ scope s, fun r => ?_⟩
    exact ⟨fun ⟨s, hs, yes⟩ => (h s r hs).mp yes, fun yes => ⟨r, rfl, yes⟩⟩

theorem project (roles : R → Way P) (d : Pact P) (scope : R → Prop)
    (h : ∀ r, d.covers (roles r) ↔ scope r) :
    Set.range (grant roles (fun r => {p | d.inForce ∧ scope r ∧ p ∈ d.signers})) =
      d.apply (Set.range roles) := by
  unfold Pact.apply grant
  rw [← Set.range_comp]
  simp only [Function.comp_def, h]

-- A different member of the group may be required on each bypass.
theorem all_bypasses {roles : R → Way P} {g : Set P}
    (before : Can (Set.range roles) gᶜ) (votes : R → Set P) :
    Blocks (Set.range (grant roles votes)) g ↔
    ∀ r, (roles r).hands ⊆ gᶜ → (roles r).release ⊆ gᶜ → ∃ p ∈ votes r, p ∈ g := by
  constructor
  · intro h r hands release
    by_contra no
    exact h.2 ⟨_, ⟨r, rfl⟩, hands, Set.union_subset release
      (fun p hp inside => no ⟨p, hp, inside⟩)⟩
  · intro every
    obtain ⟨_, ⟨r, rfl⟩, _, _⟩ := before
    refine ⟨⟨_, ⟨r, rfl⟩, Set.subset_univ _, Set.subset_univ _⟩, ?_⟩
    rintro ⟨_, ⟨s, rfl⟩, hands, release⟩
    obtain ⟨p, hp, hg⟩ := every s hands (fun _ h => release (Or.inl h))
    exact release (Or.inr hp) hg

-- Same old role lists on both fixtures. The two clauses are enforceable
-- independently; both name p. This tests the *sequential* update itself.
theorem fixtures (w : Way P) (p : P) (hl : w.hands ⊆ {p}ᶜ) (ha : w.release ⊆ {p}ᶜ)
    (a b : Prop) :
    let roles := fun _ : Bool => w
    let left := fun i : Bool => {q | i = false ∧ a ∧ q = p}
    let right := fun i : Bool => {q | i = true ∧ b ∧ q = p}
    Blocks (Set.range (grant (grant roles left) right)) {p} ↔ a ∧ b := by
  dsimp only
  have h : Can (Set.range (fun _ : Bool => w)) {p}ᶜ := ⟨_, ⟨false, rfl⟩, hl, ha⟩
  rw [consecutive, all_bypasses h]
  simp [Bool.forall_bool, hl, ha]

end Praxis.Methods
