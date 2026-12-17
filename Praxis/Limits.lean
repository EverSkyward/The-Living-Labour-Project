import Praxis.History
import Praxis.Intervals
import Praxis.Social

/- `obs w t` is the information actually available before committing on date t.
   A policy lives on H. It cannot see a completion w of that history. -/
noncomputable section
namespace Praxis.Limits
open Finset
variable {Ω H : Type*}

structure Setting (Ω H : Type*) where
  obs : Ω → ℕ → H
  need : Ω → ℕ → ℝ
  other : Ω → ℕ → ℝ
  recovery : Ω → ℕ → ℝ
  opening : Ω → ℝ
  limit : Ω → ℝ
  ceiling : H → ℝ
  limit_nonneg : ∀ w, 0 ≤ limit w
  initial : ∀ w, 0 ≤ opening w ∧ opening w ≤ limit w
  need_pos : ∀ w t, 0 < need w t

def Legal (e : Setting Ω H) := {x : H → ℝ | ∀ h, x h ∈ Set.Icc 0 (e.ceiling h)}
def extra (e : Setting Ω H) (x : H → ℝ) (w : Ω) (n : ℕ) :=
  x (e.obs w n) - e.need w n
def overrun (e : Setting Ω H) (x : H → ℝ) (w : Ω) (n : ℕ) :=
  x (e.obs w n) + e.other w n + e.recovery w n - 24
def feasible (e : Setting Ω H) (x : H → ℝ) (s : ℝ) :=
  x ∈ Legal e ∧ ∀ w n, s ≤ extra e x w n ∧
    0 ≤ Intervals.carry (e.opening w) (e.limit w) (overrun e x w) n

theorem closed_plan (e : Setting Ω H) (s : ℝ) (w : Ω) (n : ℕ) :
    IsClosed {x : H → ℝ | s ≤ extra e x w n ∧
      0 ≤ Intervals.carry (e.opening w) (e.limit w) (overrun e x w) n} := by
  have hd (t : ℕ) : Continuous (fun x => overrun e x w t) :=
    (((continuous_apply _).add continuous_const).add continuous_const).sub continuous_const
  have hc (k : ℕ) : Continuous (fun x =>
      Intervals.carry (e.opening w) (e.limit w) (overrun e x w) k) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih => exact continuous_const.min (ih.sub (hd k))
  exact (isClosed_le continuous_const ((continuous_apply _).sub continuous_const)).inter
    (isClosed_le continuous_const (hc n))

theorem infinite_horizon (e : Setting Ω H) (s : ℝ) :
    (∃ x, feasible e x s) ↔
    ∀ N : ℕ, ∃ x ∈ Legal e, ∀ w, ∀ n ≤ N, s ≤ extra e x w n ∧
      0 ≤ Intervals.carry (e.opening w) (e.limit w) (overrun e x w) n := by
  constructor
  · rintro ⟨x,hl,hx⟩ _
    exact ⟨x,hl,fun w n _ => hx w n⟩
  · intro hh
    let C (j : Ω × ℕ) := {x | s ≤ extra e x j.1 j.2 ∧
      0 ≤ Intervals.carry (e.opening j.1) (e.limit j.1) (overrun e x j.1) j.2}
    have hl : IsCompact (Legal e) := isCompact_pi_infinite fun _ => isCompact_Icc
    have hf (F : Finset (Ω × ℕ)) : (Legal e ∩ ⋂ j ∈ F, C j).Nonempty := by
      obtain ⟨x,hx,ha⟩ := hh (F.sup Prod.snd)
      exact ⟨x,hx,Set.mem_iInter₂.mpr fun j hj => ha _ _ (Finset.le_sup hj)⟩
    obtain ⟨x,hx,ha⟩ := hl.inter_iInter_nonempty C (fun j => closed_plan e s j.1 j.2) hf
    exact ⟨x,hx,fun w n => Set.mem_iInter.mp ha (w,n)⟩

-- The same information history may correspond to different reproduction
-- requirements, some of which are unobserved at the time of commitment.
theorem necessary_windows (e : Setting Ω H) {x : H → ℝ} {s : ℝ}
    (hf : feasible e x s) (w : Ω) (t k : ℕ) (hk : k ≤ t) :
    ((t-k : ℕ) : ℝ)*s ≤ Intervals.credit (e.opening w) (e.limit w) k +
      ∑ i ∈ Ico k t, (24-e.other w i-e.recovery w i-e.need w i) := by
  apply (Intervals.surplus_window _ _ _ _ _ _).mp _ t k hk
  apply (Intervals.all_intervals _ _ _).mpr
  intro n j hj
  refine le_trans (sum_le_sum fun i _ => ?_)
    ((Intervals.all_intervals _ _ _).mp (fun r => (hf.2 w r).2) n j hj)
  have a := (hf.2 w i).1
  unfold extra at a
  unfold Intervals.load overrun
  linarith

-- When normal necessary time is observable, the shortest admissible
-- working day is itself a common policy. No future information is needed.
theorem observable_iff (e : Setting Ω H) {normal : H → ℝ}
    (hobs : ∀ w t, normal (e.obs w t) = e.need w t)
    (s : ℝ) (hl : (fun h => normal h + s) ∈ Legal e) :
    (∃ x, feasible e x s) ↔
      ∀ w t, ∀ k ≤ t, ((t-k : ℕ) : ℝ)*s ≤ Intervals.credit (e.opening w) (e.limit w) k +
        ∑ i ∈ Ico k t, (24-e.other w i-e.recovery w i-e.need w i) := by
  constructor
  · rintro ⟨x,h⟩
    exact necessary_windows e h
  · intro hh
    refine ⟨_,hl,fun w n => ⟨?_,?_⟩⟩
    · simp [extra,hobs]
    · have he : overrun e (fun h => normal h+s) w =
          Intervals.load (e.need w) (e.other w) (e.recovery w) s := by
        funext t; simp [overrun,Intervals.load,hobs]
      rw [he]
      exact (Intervals.surplus_window ..).mpr (hh w) n

-- Sharp bound even when necessary time is not observable. Only histories
-- compatible with the current observation are included in the envelope.
def possible (e : Setting Ω H) (h : H) : Set ℝ :=
  {y | ∃ w t, e.obs w t = h ∧ e.need w t = y}

def envelope (e : Setting Ω H) (h : H) := sSup (possible e h)

theorem robust_iff (e : Setting Ω H)
    (reach : ∀ h, (possible e h).Nonempty)
    (bounded : ∀ h, BddAbove (possible e h)) {s : ℝ} (hs : 0 ≤ s) :
    (∃ x, feasible e x s) ↔
      ((fun h => envelope e h + s) ∈ Legal e) ∧
      ∀ w t, ∀ k ≤ t, ((t-k : ℕ) : ℝ)*s ≤ Intervals.credit (e.opening w) (e.limit w) k +
        ∑ i ∈ Ico k t, (24-e.other w i-e.recovery w i-envelope e (e.obs w i)) := by
  have hl (w : Ω) (t : ℕ) : e.need w t ≤ envelope e (e.obs w t) :=
    le_csSup (bounded _) ⟨w,t,rfl,rfl⟩
  have hp (h : H) : 0 ≤ envelope e h + s := by
    obtain ⟨_,w,t,rfl,rfl⟩ := reach h
    linarith [hl w t,e.need_pos w t]
  constructor
  · rintro ⟨x,hx⟩
    have hx' (h : H) : envelope e h+s ≤ x h := by
      rw [← le_sub_iff_add_le]
      apply csSup_le (reach h)
      rintro y ⟨w,t,rfl,rfl⟩
      have he := (hx.2 w t).1
      unfold extra at he
      linarith
    refine ⟨fun h => ⟨hp h,(hx' h).trans (hx.1 h).2⟩,fun w t k hk => ?_⟩
    apply (Intervals.surplus_window _ _ (fun i => envelope e (e.obs w i))
      (e.other w) (e.recovery w) s).mp _ t k hk
    apply (Intervals.all_intervals _ _ _).mpr
    intro n j hj
    refine le_trans (sum_le_sum fun i _ => ?_)
      ((Intervals.all_intervals _ _ _).mp (fun r => (hx.2 w r).2) n j hj)
    unfold Intervals.load overrun
    linarith [hx' (e.obs w i)]
  · rintro ⟨hx,hh⟩
    refine ⟨_,hx,fun w n => ⟨?_,?_⟩⟩
    · change s ≤ envelope e (e.obs w n) + s - e.need w n
      linarith [hl w n]
    · exact (Intervals.surplus_window _ _ (fun i => envelope e (e.obs w i))
        (e.other w) (e.recovery w) s).mpr (hh w) n

-- Two individually workable shift arrangements may be jointly impossible:
-- high necessary time in one history and a tight deadline in the other.
theorem hidden_need :
    let need := fun a : Bool => if a then (7:ℝ) else 4
    let latest := fun a : Bool => if a then (10:ℝ) else 7
    (∀ a, ∃ h, need a + 2 ≤ h ∧ h ≤ latest a) ∧
      (¬ ∃ h, ∀ a, need a + 2 ≤ h ∧ h ≤ latest a) ∧
      (∃ h, ∀ a, need a ≤ h ∧ h ≤ latest a) := by
  intro n c
  refine ⟨fun a => ⟨n a+2,le_rfl,?_⟩,?_,⟨7,fun a => ?_⟩⟩
  · cases a <;> norm_num [n,c]
  · rintro ⟨h,hh⟩
    have a := (hh true).1
    have b := (hh false).2
    norm_num [n,c] at a b
    linarith
  · cases a <;> norm_num [n,c]

end Praxis.Limits
