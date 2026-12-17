import Praxis.Basic

namespace Praxis.Turn

noncomputable section

open scoped BigOperators

def totalTime (p c : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (p + c)

def CanTurn (T p c : ℝ) (n : ℕ) : Prop :=
  totalTime p c n ≤ T

def ExactTurns (T p c : ℝ) (n : ℕ) : Prop :=
  CanTurn T p c n ∧ ∀ m : ℕ, CanTurn T p c m → m ≤ n

theorem exactTurns_iff (T p c : ℝ) (n : ℕ) (hcycle : 0 < p + c) :
    ExactTurns T p c n ↔ totalTime p c n ≤ T ∧ T < totalTime p c (n + 1) := by
  constructor
  · rintro ⟨hn, hmax⟩
    refine ⟨hn, lt_of_not_ge ?_⟩
    intro hnext
    exact (Nat.not_succ_le_self n) (hmax (n + 1) hnext)
  · rintro ⟨hn, hnext⟩
    refine ⟨hn, fun m hm => ?_⟩
    by_contra! hnm
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hnm)
    have htime : totalTime p c (n + 1) ≤ totalTime p c m :=
      mul_le_mul_of_nonneg_right hcast hcycle.le
    exact (not_le_of_gt hnext) (htime.trans hm)

theorem canTurn_of_shorter_circulation (T p c c' : ℝ) (n : ℕ)
    (hc : c' ≤ c) (hn : CanTurn T p c n) : CanTurn T p c' n := by
  have htime : totalTime p c' n ≤ totalTime p c n :=
    mul_le_mul_of_nonneg_left (add_le_add_left hc p) (Nat.cast_nonneg n)
  exact htime.trans hn

theorem exactTurns_le_of_shorter_circulation (T p c c' : ℝ) (n m : ℕ)
    (hc : c' ≤ c) (hn : ExactTurns T p c n) (hm : ExactTurns T p c' m) :
    n ≤ m :=
  hm.2 n (canTurn_of_shorter_circulation T p c c' n hc hn.1)

def annualSurplusRate (s v : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * s / v

theorem annualSurplusRate_le (s v : ℝ) (n m : ℕ)
    (hs : 0 ≤ s) (hv : 0 < v) (hnm : n ≤ m) :
    annualSurplusRate s v n ≤ annualSurplusRate s v m := by
  have hcast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  exact (div_le_div_iff_of_pos_right hv).2 (mul_le_mul_of_nonneg_right hcast hs)

theorem annualSurplusRate_lt_iff (s v : ℝ) (n m : ℕ) (hs : 0 < s) (hv : 0 < v) :
    annualSurplusRate s v n < annualSurplusRate s v m ↔ n < m := by
  unfold annualSurplusRate
  rw [div_lt_div_iff_of_pos_right hv, mul_lt_mul_iff_of_pos_right hs]
  exact Nat.cast_lt

def transferredValue (n : ℕ) (d : ℝ) : ℝ :=
  (n : ℝ) * d

def RecoversTransfer (n : ℕ) (d a : ℝ) : Prop :=
  a = transferredValue n d

/-- Replacing one worn-out unit requires its current price and one obtainable unit. -/
def CanReplace (a b available : ℝ) : Prop :=
  b ≤ a ∧ 1 ≤ available

theorem canReplace_iff_price_covered_of_physical_enough (a b available : ℝ)
    (hphysical : 1 ≤ available) : CanReplace a b available ↔ b ≤ a :=
  ⟨And.left, fun hmoney => ⟨hmoney, hphysical⟩⟩

theorem cannotReplace_of_physical_shortage (a b available : ℝ)
    (hphysical : available < 1) : ¬ CanReplace a b available :=
  fun h => (not_le_of_gt hphysical) h.2

theorem recoversTransfer_but_price_not_covered :
    RecoversTransfer 2 3 6 ∧ (1 : ℝ) ≤ 1 ∧ (6 : ℝ) < 7 ∧ ¬ CanReplace 6 7 1 := by
  norm_num [RecoversTransfer, transferredValue, CanReplace]

theorem recoversTransfer_and_price_covered_but_unavailable :
    RecoversTransfer 2 3 6 ∧ (5 : ℝ) ≤ 6 ∧ (0 : ℝ) < 1 ∧ ¬ CanReplace 6 5 0 := by
  norm_num [RecoversTransfer, transferredValue, CanReplace]

def StockBalance {ι : Type*} (f delivered usedNext : ℕ → ι → ℝ) : Prop :=
  ∀ (t : ℕ) (i : ι), f (t + 1) i = f t i + delivered t i - usedNext t i

def NoShortage {ι : Type*} (f delivered usedNext : ℕ → ι → ℝ) : Prop :=
  (∀ i, 0 ≤ f 0 i) ∧ ∀ (t : ℕ) (i : ι), usedNext t i ≤ f t i + delivered t i

/-- The prefix of length `t` counts the deliveries and uses in the transitions to `f t`. -/
def PrefixWithinSupply {ι : Type*} (f delivered usedNext : ℕ → ι → ℝ) : Prop :=
  ∀ (t : ℕ) (i : ι), (∑ k ∈ Finset.range t, usedNext k i) ≤
    f 0 i + ∑ k ∈ Finset.range t, delivered k i

theorem stock_eq_prefix {ι : Type*} {f delivered usedNext : ℕ → ι → ℝ}
    (hbalance : StockBalance f delivered usedNext) (t : ℕ) (i : ι) :
    f t i = f 0 i + (∑ k ∈ Finset.range t, delivered k i) -
      ∑ k ∈ Finset.range t, usedNext k i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hbalance t i, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

theorem noShortage_iff_prefixWithinSupply {ι : Type*} {f delivered usedNext : ℕ → ι → ℝ}
    (hbalance : StockBalance f delivered usedNext) :
    NoShortage f delivered usedNext ↔ PrefixWithinSupply f delivered usedNext := by
  have hstock (t : ℕ) (i : ι) :
      0 ≤ f t i ↔ (∑ k ∈ Finset.range t, usedNext k i) ≤
        f 0 i + ∑ k ∈ Finset.range t, delivered k i := by
    rw [stock_eq_prefix hbalance t i, sub_nonneg]
  constructor
  · rintro ⟨hinitial, hperiod⟩ t i
    apply (hstock t i).1
    cases t with
    | zero => exact hinitial i
    | succ t =>
      rw [hbalance t i]
      exact sub_nonneg.mpr (hperiod t i)
  · intro hprefix
    refine ⟨fun i => (hstock 0 i).2 (hprefix 0 i), fun t i => ?_⟩
    have hnext := (hstock (t + 1) i).2 (hprefix (t + 1) i)
    rw [hbalance t i] at hnext
    exact sub_nonneg.mp hnext

/-- Two inputs arrive in quantities `(2, 2)`, exactly matching the original use. -/
def twoDeliveries (_ : ℕ) (_ : Fin 2) : ℝ := 2

/-- Only the first next-period allocation changes, from `(2, 2)` to `(3, 1)`. -/
def twoReallocatedUses (t : ℕ) (i : Fin 2) : ℝ :=
  if t = 0 then (if i = 0 then 3 else 1) else 2

/-- The signed balance for the proposed usage; a negative entry records its shortfall. -/
def twoReallocatedStock (t : ℕ) (i : Fin 2) : ℝ :=
  if t = 0 then 0 else (if i = 0 then -1 else 1)

theorem twoInputs_original_scale :
    StockBalance (fun _ _ => 0) twoDeliveries twoDeliveries ∧
      NoShortage (fun _ _ => 0) twoDeliveries twoDeliveries := by
  constructor
  · intro t i
    simp [twoDeliveries]
  · constructor
    · intro i
      exact le_rfl
    · intro t i
      simp [twoDeliveries]

theorem twoInputs_reallocation :
    StockBalance twoReallocatedStock twoDeliveries twoReallocatedUses ∧
      ¬ NoShortage twoReallocatedStock twoDeliveries twoReallocatedUses ∧
      twoReallocatedStock 1 0 = -1 ∧ twoReallocatedStock 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t i
    cases t with
    | zero =>
      by_cases hi : i = 0 <;>
        norm_num [twoReallocatedStock, twoDeliveries, twoReallocatedUses, hi]
    | succ t =>
      by_cases hi : i = 0 <;>
        norm_num [twoReallocatedStock, twoDeliveries, twoReallocatedUses, hi]
  · intro h
    have hfirst := h.2 0 0
    norm_num [twoReallocatedStock, twoDeliveries, twoReallocatedUses] at hfirst
  · norm_num [twoReallocatedStock]
  · norm_num [twoReallocatedStock]

end

end Praxis.Turn
