import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Basic

/- One specified operation, place and deadline. Each way is an independently
   established possibility, not a rule predicting output. The two roles may
   overlap. Withholding approval and declining to work are different acts. -/
namespace Praxis.Cooperation

variable {P : Type*}

structure Way (P : Type*) where
  hands : Set P
  release : Set P

def CanWith (s : Set (Way P)) (labour assent : Set P) : Prop :=
  ∃ w ∈ s, w.hands ⊆ labour ∧ w.release ⊆ assent

-- Outsiders withhold both kinds of cooperation. Insiders can coordinate.
def Can (s : Set (Way P)) (inside : Set P) := CanWith s inside inside

-- A broken machine does not make everyone indispensable.
def Blocks (s : Set (Way P)) (group : Set P) :=
  Can s Set.univ ∧ ¬ Can s groupᶜ

theorem comparison (s t : Set (Way P)) :
    (∀ c, Can s c → Can t c) ↔
    ∀ w ∈ s, ∃ v ∈ t, v.hands ∪ v.release ⊆ w.hands ∪ w.release := by
  constructor
  · intro h w hw
    obtain ⟨v, hv, hl, ha⟩ := h (w.hands ∪ w.release)
      ⟨w, hw, Set.subset_union_left, Set.subset_union_right⟩
    exact ⟨v, hv, Set.union_subset hl ha⟩
  · rintro h c ⟨w, hw, hl, ha⟩
    obtain ⟨v, hv, hs⟩ := h w hw
    have sub := hs.trans (Set.union_subset hl ha)
    exact ⟨v, hv, Set.subset_union_left.trans sub, Set.subset_union_right.trans sub⟩

-- The old way needs the whole crew. Extra votes of people already doing
-- the job do not show up in the results of joint withdrawals.
def manual (crew keys : Set P) : Set (Way P) := {⟨crew, keys⟩}

theorem manual_iff (crew keys c : Set P) :
    Can (manual crew keys) c ↔ crew ⊆ c ∧ keys ⊆ c := by
  simp [Can, CanWith, manual]

theorem hidden_votes {crew votes : Set P} (hv : votes ⊆ crew) (keys c : Set P) :
    Can (manual crew keys) c ↔ Can (manual crew (keys ∪ votes)) c := by
  rw [manual_iff, manual_iff]
  exact ⟨fun h => ⟨h.1, Set.union_subset h.2 (hv.trans h.1)⟩,
    fun h => ⟨h.1, Set.subset_union_left.trans h.2⟩⟩

/- Dated person-slots on one identified fixture. A successful independent
   trial has an actual work record. Acceptance/delivery and availability
   next shift are checked separately. Nothing forces a trial to succeed. -/
structure Episode (P : Type*) where
  making : Finset (P × ℕ)
  trials : Finset (P × ℕ)
  passed : Finset (P × ℕ)
  witnessed : passed ⊆ trials
  available : Finset P
  delivered : Prop
  origin : delivered → making.Nonempty

variable [DecidableEq P]

def Episode.time (e : Episode P) := (e.making ∪ e.trials).card

def Episode.operators (e : Episode P) :=
  e.passed.image Prod.fst ∩ e.available

-- Lasting access to the new way is conditional on the effective release
-- rule. The first argument contains only alternatives still possible.
def withTool (s : Set (Way P)) (e : Episode P) (keys : Set P) : Set (Way P) :=
  s ∪ {w | e.delivered ∧ ∃ p ∈ e.operators, w = ⟨{p}, keys⟩}

theorem withTool_iff (s : Set (Way P)) (e : Episode P) (keys l a : Set P) :
    CanWith (withTool s e keys) l a ↔
    CanWith s l a ∨ (e.delivered ∧ keys ⊆ a ∧ ∃ p ∈ e.operators, p ∈ l) := by
  constructor
  · rintro ⟨w, hw | ⟨hd, p, hp, rfl⟩, hl, ha⟩
    · exact Or.inl ⟨w, hw, hl, ha⟩
    · exact Or.inr ⟨hd, ha, p, hp, Set.singleton_subset_iff.mp hl⟩
  · rintro (⟨w, hw, hl, ha⟩ | ⟨hd, ha, p, hp, hl⟩)
    · exact ⟨w, Or.inl hw, hl, ha⟩
    · exact ⟨⟨{p}, keys⟩, Or.inr ⟨hd, p, hp, rfl⟩, Set.singleton_subset_iff.mpr hl, ha⟩

-- A new exclusive key cannot block a pre-existing independent way.
theorem blocking_change {s : Set (Way P)} (live : Can s Set.univ)
    (e : Episode P) (keys g : Set P) :
    Blocks (withTool s e keys) g ↔
    Blocks s g ∧ (e.delivered → keys ⊆ gᶜ → (e.operators : Set P) ⊆ g) := by
  constructor
  · intro h
    have hn := mt (withTool_iff s e keys gᶜ gᶜ).mpr h.2
    refine ⟨⟨live, fun old => hn (Or.inl old)⟩, ?_⟩
    intro hd hk p hp
    by_contra hpg
    exact hn (Or.inr ⟨hd, hk, p, hp, hpg⟩)
  · rintro ⟨⟨_, ho⟩, h⟩
    refine ⟨(withTool_iff s e keys _ _).mpr (Or.inl live), ?_⟩
    intro hc
    rcases (withTool_iff s e keys _ _).mp hc with old | ⟨hd, hk, p, hp, hn⟩
    · exact ho old
    · exact hn (h hd hk hp)

-- Same task, same people and same exercise of labour. Only the continuing
-- release rule differs. Exactly when does the difference become visible?
def next (crew keys : Set P) (e : Episode P) :=
  withTool (manual crew keys) e keys

-- Positive counterpart to the impossibility result below. Under this
-- specific continuation, testing assent separately suffices; no list of
-- key holders is needed as an additional argument on the right.
theorem update_from_roles (crew keys : Set P) (e : Episode P) (l a : Set P) :
    CanWith (next crew keys e) l a ↔
    CanWith (manual crew keys) l a ∨
      (e.delivered ∧ CanWith (manual crew keys) Set.univ a ∧
        ∃ p ∈ e.operators, p ∈ l) := by
  have consent : CanWith (manual crew keys) Set.univ a ↔ keys ⊆ a := by
    simp [CanWith, manual]
  rw [next, withTool_iff, consent]

theorem revealed_votes {crew votes : Set P} (hv : votes ⊆ crew)
    (keys : Set P) (e : Episode P) :
    (∃ c, Can (next crew keys e) c ∧ ¬ Can (next crew (keys ∪ votes) e) c) ↔
    e.delivered ∧ ∃ p ∈ e.operators, ∃ v ∈ votes, v ∉ keys ∧ v ≠ p := by
  constructor
  · rintro ⟨c, hc, hn⟩
    rcases (withTool_iff _ _ _ _ _).mp hc with old | ⟨hd, hk, p, hp, hpc⟩
    · exact (hn ((withTool_iff _ _ _ _ _).mpr
        (Or.inl ((hidden_votes hv keys c).mp old)))).elim
    · have missing : ¬ votes ⊆ c := fun h => hn ((withTool_iff _ _ _ _ _).mpr
        (Or.inr ⟨hd, Set.union_subset hk h, p, hp, hpc⟩))
      obtain ⟨v, hm, out⟩ := Set.not_subset.mp missing
      exact ⟨hd, p, hp, v, hm, fun h => out (hk h), fun he => out (he ▸ hpc)⟩
  · rintro ⟨hd, p, hp, v, hm, out, ne⟩
    refine ⟨insert p keys, (withTool_iff _ _ _ _ _).mpr
      (Or.inr ⟨hd, Set.subset_insert _ _, p, hp, Set.mem_insert _ _⟩), ?_⟩
    intro hc
    have no : v ∉ insert p keys := fun h => (Set.mem_insert_iff.mp h).elim ne out
    rcases (withTool_iff _ _ _ _ _).mp hc with old | ⟨_, hk, _⟩
    · exact no (((manual_iff _ _ _).mp old).1 (hv hm))
    · exact no (hk (Or.inr hm))

-- Even the complete map of capable groups before the change, with the
-- entire episode held fixed, need not determine the new map.
theorem no_update_from_groups {crew votes : Set P} (hv : votes ⊆ crew)
    (keys : Set P) (e : Episode P) (hd : e.delivered)
    (diff : ∃ p ∈ e.operators, ∃ v ∈ votes, v ∉ keys ∧ v ≠ p) :
    ¬ ∃ f : (Set P → Prop) → (Set P → Prop),
      ∀ k, f (Can (manual crew k)) = Can (next crew k e) := by
  obtain ⟨c, yes, no⟩ := (revealed_votes hv keys e).mpr ⟨hd, diff⟩
  rintro ⟨f, hf⟩
  have eq : Can (manual crew keys) = Can (manual crew (keys ∪ votes)) :=
    funext fun c => propext (hidden_votes hv keys c)
  rw [← hf, eq, hf] at yes
  exact no yes

-- New operators all come from the original crew. No member of the group
-- whose withdrawal is tested has a separate release key.
theorem crew_block {crew keys g : Set P} {e : Episode P} (hd : e.delivered)
    (pos : e.operators.Nonempty) (inside : (e.operators : Set P) ⊆ crew)
    (outside : keys ⊆ gᶜ) :
    Blocks (next crew keys e) g ↔ (e.operators : Set P) ⊆ g := by
  have live := (manual_iff crew keys Set.univ).mpr ⟨Set.subset_univ _, Set.subset_univ _⟩
  rw [next, blocking_change live]
  refine ⟨fun h => h.2 hd outside, fun sub => ⟨⟨live, ?_⟩, fun _ _ => sub⟩⟩
  obtain ⟨p, hp⟩ := pos
  intro h
  exact ((manual_iff _ _ _).mp h).1 (inside hp) (sub hp)

-- Bypassing every group of at most k crew members is a stronger claim
-- than exhibiting k people who can each be replaced separately.
def Bypass (s : Set (Way P)) (crew : Set P) (k : ℕ) :=
  ∀ g : Finset P, (g : Set P) ⊆ crew → g.card ≤ k → Can s (g : Set P)ᶜ

theorem bypass_iff {crew keys : Set P} {e : Episode P} (hd : e.delivered)
    (pos : e.operators.Nonempty) (inside : (e.operators : Set P) ⊆ crew)
    (apart : Disjoint keys crew) (k : ℕ) :
    Bypass (next crew keys e) crew k ↔ k < e.operators.card := by
  constructor
  · intro h
    by_contra! bound
    have out : keys ⊆ (e.operators : Set P)ᶜ :=
      fun _ hk hp => Set.disjoint_left.mp apart hk (inside hp)
    exact ((crew_block hd pos inside out).mpr (Set.Subset.rfl)).2
      (h e.operators inside bound)
  · intro h g hg n
    obtain ⟨p, hp, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (n.trans_lt h)
    have out : keys ⊆ (g : Set P)ᶜ := fun _ hk h' => Set.disjoint_left.mp apart hk (hg h')
    exact (withTool_iff _ _ _ _ _).mpr (Or.inr ⟨hd, out, p, hp, hn⟩)

theorem labour_bound {crew keys : Set P} {e : Episode P} (hd : e.delivered)
    (pos : e.operators.Nonempty) (inside : (e.operators : Set P) ⊆ crew)
    (apart : Disjoint keys crew) {k : ℕ} (h : Bypass (next crew keys e) crew k) :
    (e.making \ e.trials).card + (k + 1) ≤ e.time := by
  have bound := (bypass_iff hd pos inside apart k).mp h
  have n : e.operators.card ≤ e.trials.card :=
    (Finset.card_le_card Finset.inter_subset_left).trans
      (Finset.card_image_le.trans (Finset.card_le_card e.witnessed))
  have count := Finset.card_union_add_card_inter e.making e.trials
  have overlap := Finset.card_sdiff_add_card_inter e.making e.trials
  unfold Episode.time
  omega

-- One simultaneous decision, no proxy and no collecting signatures in
-- sequence. Each worker has one contiguous opportunity to join it.
def present (crew : Set P) (a b : P → ℕ) (t : ℕ) :=
  {p | p ∈ crew ∧ a p ≤ t ∧ t < b p}

theorem joint_window {crew keys : Set P} {e : Episode P} (hd : e.delivered)
    (pos : e.operators.Nonempty) (inside : (e.operators : Set P) ⊆ crew)
    (apart : Disjoint keys crew) (a b : P → ℕ) :
    (∃ t, Blocks (next crew keys e) (present crew a b t)) ↔
    ∀ i ∈ e.operators, ∀ j ∈ e.operators, a i < b j := by
  have out (t) : keys ⊆ (present crew a b t)ᶜ :=
    fun _ hk h => Set.disjoint_left.mp apart hk h.1
  constructor
  · rintro ⟨t, h⟩ i hi j hj
    have cover := (crew_block hd pos inside (out t)).mp h
    exact lt_of_le_of_lt (cover hi).2.1 (cover hj).2.2
  · intro h
    obtain ⟨i, hi, latest⟩ := Finset.exists_max_image _ a pos
    refine ⟨a i, (crew_block hd pos inside (out _)).mpr ?_⟩
    exact fun j hj => ⟨inside hj, latest j hj, h i hi j hj⟩

-- Participants 1 and 2 make the fixture together, then each passes a
-- separate test. Participant 0 holds the workshop key. Four person-slots.
def fixture : Episode ℕ where
  making := {(1, 0), (2, 0)}
  trials := {(1, 1), (2, 2)}
  passed := {(1, 1), (2, 2)}
  witnessed := fun _ h => h
  available := {1, 2}
  delivered := True
  origin := fun _ => ⟨(1, 0), by decide⟩

theorem two_workers :
    let team : Set ℕ := {1, 2}
    let keys : Set ℕ := {0}
    let s := next team keys fixture
    fixture.time = 4 ∧ Bypass s team 1 ∧ ¬ Bypass s team 2 ∧
      Can s {0, 1} ∧ ¬ Can (next team (keys ∪ team) fixture) {0, 1} := by
  intro team keys s
  have pos : fixture.operators.Nonempty := ⟨1, by decide⟩
  have ins : (fixture.operators : Set ℕ) ⊆ team := by
    change (↑({1, 2} : Finset ℕ) : Set ℕ) ⊆ team
    simp [team]
  have apart : Disjoint keys team := by simp [keys, team]
  have test := bypass_iff (e := fixture) (by trivial) pos ins apart
  refine ⟨by decide, (test 1).mpr (by decide), mt (test 2).mp (by decide), ?_, ?_⟩
  · exact (withTool_iff _ _ _ _ _).mpr (Or.inr
      ⟨True.intro, by simp [keys], 1, by decide, by simp⟩)
  · intro h
    have need : (2 : ℕ) ∈ ({0, 1} : Set ℕ) := by
      rcases (withTool_iff _ _ _ _ _).mp h with old | ⟨_, ha, _⟩
      · exact ((manual_iff _ _ _).mp old).1 (by simp [team])
      · exact ha (Or.inr (by simp [team]))
    simp at need

/- Any family of workable teams, with the same required assents for all
   methods of this particular operation. Only the earlier example requires
   the alternatives to be a full crew and individual operators. -/
section Register
omit [DecidableEq P]

def uniform (teams : Set (Set P)) (keys : Set P) : Set (Way P) :=
  {w | w.hands ∈ teams ∧ w.release = keys}

def essential (teams : Set (Set P)) : Set P :=
  {p | ∀ h ∈ teams, p ∈ h}

theorem without_one (teams : Set (Set P)) (keys : Set P) (p : P) :
    Can (uniform teams keys) {p}ᶜ ↔ p ∉ essential teams ∧ p ∉ keys := by
  constructor
  · rintro ⟨w, ⟨hw, eq⟩, hl, ha⟩
    exact ⟨fun h => hl (h w.hands hw) rfl, fun hk => ha (eq.symm ▸ hk) rfl⟩
  · rintro ⟨hn, hk⟩
    change ¬ ∀ h ∈ teams, p ∈ h at hn
    push Not at hn
    obtain ⟨h, ht, hp⟩ := hn
    refine ⟨⟨h, keys⟩, ⟨ht, rfl⟩, ?_, ?_⟩
    · exact fun x hx (eq : x = p) => hp (eq ▸ hx)
    · exact fun x hx (eq : x = p) => hk (eq ▸ hx)

-- With the teams fixed, agreement of all combined withdrawal tests
-- determines precisely the assents outside the technically essential set.
theorem same_groups (teams : Set (Set P)) (k l : Set P) :
    Can (uniform teams k) = Can (uniform teams l) ↔
    ∀ p, p ∉ essential teams → (p ∈ k ↔ p ∈ l) := by
  constructor
  · intro eq p hp
    have test := congrFun eq {p}ᶜ
    have hn : p ∉ k ↔ p ∉ l := by
      simpa only [without_one, hp, not_false_eq_true, true_and] using (iff_of_eq test)
    exact not_iff_not.mp hn
  · intro same
    have keep (a b : Set P) (h : ∀ p, p ∉ essential teams → p ∈ b → p ∈ a)
        (c : Set P) : Can (uniform teams a) c → Can (uniform teams b) c := by
      rintro ⟨w, ⟨hw, eq⟩, hl, ha⟩
      refine ⟨⟨w.hands, b⟩, ⟨hw, rfl⟩, hl, ?_⟩
      intro p hb
      by_cases hp : p ∈ essential teams
      · exact hl (hp w.hands hw)
      · exact ha (eq.symm ▸ h p hp hb)
    exact funext fun c => propext ⟨keep k l (fun p hp => (same p hp).mpr) c,
      keep l k (fun p hp => (same p hp).mp) c⟩

-- On the named domain the effective settlement replaces earlier rules;
-- outside it they persist. An unsuccessful demand does not enter the domain.
def amend (keys domain granted : Set P) : Set P :=
  (keys \ domain) ∪ (domain ∩ granted)

def gap (before after : Set (Set P)) (domain : Set P) : Set P :=
  essential before \ (essential after ∪ domain)

theorem next_groups {before : Set (Set P)} {k l : Set P}
    (old : Can (uniform before k) = Can (uniform before l))
    (after : Set (Set P)) (domain granted : Set P) :
    Can (uniform after (amend k domain granted)) =
      Can (uniform after (amend l domain granted)) ↔
    ∀ p ∈ gap before after domain, (p ∈ k ↔ p ∈ l) := by
  rw [same_groups]
  have was := (same_groups _ _ _).mp old
  constructor
  · intro h p hp
    have hn : p ∉ domain := fun hd => hp.2 (Or.inr hd)
    simpa [amend, hn] using h p (fun ha => hp.2 (Or.inl ha))
  · intro h p ha
    by_cases hd : p ∈ domain
    · simp [amend, hd]
    have eq : p ∈ k ↔ p ∈ l := by
      by_cases hb : p ∈ essential before
      · exact h p ⟨hb, fun he => he.elim ha hd⟩
      · exact was p hb
    simpa [amend, hd] using eq

-- Minimal among lists of individual assent checks. No restrictions on
-- earlier key sets are imposed. A known linkage of votes can reduce the list.
theorem minimal_register (before after : Set (Set P)) (domain granted ask : Set P) :
    (∀ k l : Set P, Can (uniform before k) = Can (uniform before l) →
      (∀ p ∈ ask, p ∈ k ↔ p ∈ l) →
      Can (uniform after (amend k domain granted)) =
        Can (uniform after (amend l domain granted))) ↔
    gap before after domain ⊆ ask := by
  constructor
  · intro suff p hp
    by_contra skip
    have eq : Can (uniform before ∅) = Can (uniform before {p}) := by
      apply (same_groups _ _ _).mpr
      exact fun q hq => ⟨False.elim, fun (e : q = p) => hq (e.symm ▸ hp.1)⟩
    have seen : ∀ q ∈ ask, q ∈ (∅ : Set P) ↔ q ∈ ({p} : Set P) :=
      fun q hq => ⟨False.elim, fun (e : q = p) => skip (e ▸ hq)⟩
    exact ((next_groups eq after domain granted).mp (suff _ _ eq seen) p hp).mpr rfl
  · intro cover k l eq seen
    exact (next_groups eq after domain granted).mpr fun p hp => seen p (cover hp)

end Register

section Settlement
omit [DecidableEq P]

-- A binding agreement adds required assents on the methods it covers.
-- It does not erase older methods or put an operator at the workstation.
structure Pact (P : Type*) where
  inForce : Prop
  covers : Way P → Prop
  signers : Set P

def Pact.apply (d : Pact P) (s : Set (Way P)) : Set (Way P) :=
  (fun w => ⟨w.hands, w.release ∪ {p | d.inForce ∧ d.covers w ∧ p ∈ d.signers}⟩) '' s

theorem pact_iff (d : Pact P) (s : Set (Way P)) (l a : Set P) :
    CanWith (d.apply s) l a ↔
    ∃ w ∈ s, w.hands ⊆ l ∧ w.release ⊆ a ∧
      (d.inForce → d.covers w → d.signers ⊆ a) := by
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hl, ha⟩
    exact ⟨w, hw, hl, fun _ hp => ha (Or.inl hp),
      fun hd hc _ hp => ha (Or.inr ⟨hd, hc, hp⟩)⟩
  · rintro ⟨w, hw, hl, ha, hs⟩
    exact ⟨_, ⟨w, hw, rfl⟩, hl, Set.union_subset ha (fun _ h => hs h.1 h.2.1 h.2.2)⟩

-- Compare with the same workshop and the same techniques without the pact.
-- The agreement need only cover ways that would let the group be bypassed.
theorem gained_block {s : Set (Way P)} {g : Set P} (could : Can s gᶜ)
    (d : Pact P) :
    Blocks (d.apply s) g ↔
    d.inForce ∧ (∃ p ∈ d.signers, p ∈ g) ∧
      ∀ w ∈ s, w.hands ⊆ gᶜ → w.release ⊆ gᶜ → d.covers w := by
  constructor
  · intro h
    have need : ∀ w ∈ s, w.hands ⊆ gᶜ → w.release ⊆ gᶜ →
        d.inForce ∧ d.covers w ∧ ¬ d.signers ⊆ gᶜ := by
      intro w hw hl ha
      have hn := h.2
      change ¬ CanWith _ _ _ at hn
      exact ⟨by_contra fun hd => hn ((pact_iff _ _ _ _).mpr
          ⟨w, hw, hl, ha, fun h' => (hd h').elim⟩),
        by_contra fun hc => hn ((pact_iff _ _ _ _).mpr
          ⟨w, hw, hl, ha, fun _ h' => (hc h').elim⟩),
        fun sub => hn ((pact_iff _ _ _ _).mpr ⟨w, hw, hl, ha, fun _ _ => sub⟩)⟩
    obtain ⟨v, hv, l, a⟩ := could
    obtain ⟨hd, _, hn⟩ := need v hv l a
    obtain ⟨p, hp, hg⟩ := Set.not_subset.mp hn
    exact ⟨hd, ⟨p, hp, not_not.mp hg⟩, fun _ hw hl ha => (need _ hw hl ha).2.1⟩
  · rintro ⟨hd, ⟨p, hp, hg⟩, covers⟩
    obtain ⟨v, hv, _, _⟩ := could
    refine ⟨(pact_iff _ _ _ _).mpr
      ⟨v, hv, Set.subset_univ _, Set.subset_univ _, fun _ _ => Set.subset_univ _⟩, ?_⟩
    intro h
    obtain ⟨w, hw, hl, ha, hs⟩ := (pact_iff _ _ _ _).mp h
    exact hs hd (covers w hw hl ha) hp hg

end Settlement

section Evidence
omit [DecidableEq P]

-- Each observation records which assents were supplied, not who was at
-- work. A refusal counts only if independently traced to missing consent.
def Fits (yes no : Set (Set P)) (keys : Set P) :=
  (∀ a ∈ yes, keys ⊆ a) ∧ (∀ a ∈ no, ¬ keys ⊆ a)

-- If any admissible list fits inside a proposed bound, the largest
-- candidate inside that bound fits as well.
theorem fits_under (yes no : Set (Set P)) (c : Set P) :
    (∃ k, Fits yes no k ∧ k ⊆ c) ↔
    ∀ a ∈ no, ¬ essential yes ∩ c ⊆ a := by
  constructor
  · rintro ⟨k, ⟨pos, neg⟩, sub⟩ a ha incl
    exact neg a ha (fun _ hp => incl ⟨fun b hb => pos b hb hp, sub hp⟩)
  · intro h
    exact ⟨essential yes ∩ c, ⟨fun a ha _ hp => hp.1 a ha, h⟩, Set.inter_subset_right⟩

theorem amended_iff (teams : Set (Set P)) (k domain granted c : Set P) :
    Can (uniform teams (amend k domain granted)) c ↔
    (∃ h ∈ teams, h ⊆ c) ∧ domain ∩ granted ⊆ c ∧ k ⊆ c ∪ domain := by
  constructor
  · rintro ⟨w, ⟨hw, eq⟩, hl, ha⟩
    rw [eq] at ha
    refine ⟨⟨w.hands, hw, hl⟩, fun _ hp => ha (Or.inr hp), ?_⟩
    intro p hp
    by_cases hd : p ∈ domain
    · exact Or.inr hd
    · exact Or.inl (ha (Or.inl ⟨hp, hd⟩))
  · rintro ⟨⟨h, hw, hl⟩, hg, hk⟩
    refine ⟨⟨h, amend k domain granted⟩, ⟨hw, rfl⟩, hl, Set.union_subset ?_ hg⟩
    exact fun _ hp => (hk hp.1).resolve_right hp.2

theorem possible_with (yes no teams : Set (Set P)) (domain granted c : Set P) :
    (∃ k, Fits yes no k ∧ Can (uniform teams (amend k domain granted)) c) ↔
    (∃ h ∈ teams, h ⊆ c) ∧ domain ∩ granted ⊆ c ∧
      ∀ a ∈ no, ¬ essential yes ∩ (c ∪ domain) ⊆ a := by
  rw [← fits_under]
  constructor
  · rintro ⟨k, fit, can⟩
    obtain ⟨hw, hg, hk⟩ := (amended_iff _ _ _ _ _).mp can
    exact ⟨hw, hg, k, fit, hk⟩
  · rintro ⟨hw, hg, k, fit, hk⟩
    exact ⟨k, fit, (amended_iff _ _ _ _ _).mpr ⟨hw, hg, hk⟩⟩

theorem certain_with {yes no : Set (Set P)} (consistent : ∃ k, Fits yes no k)
    (teams : Set (Set P)) (domain granted c : Set P) :
    (∀ k, Fits yes no k → Can (uniform teams (amend k domain granted)) c) ↔
    (∃ h ∈ teams, h ⊆ c) ∧ domain ∩ granted ⊆ c ∧ essential yes ⊆ c ∪ domain := by
  obtain ⟨k, pos, neg⟩ := consistent
  have top : Fits yes no (essential yes) :=
    ⟨fun a ha _ hp => hp a ha,
      fun a ha sub => neg a ha fun _ hp => sub (fun b hb => pos b hb hp)⟩
  constructor
  · exact fun h => (amended_iff _ _ _ _ _).mp (h _ top)
  · rintro ⟨hw, hg, sub⟩ l fit
    exact (amended_iff _ _ _ _ _).mpr
      ⟨hw, hg, fun _ hp => sub (fun a ha => fit.1 a ha hp)⟩

end Evidence

end Praxis.Cooperation
