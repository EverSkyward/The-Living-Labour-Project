import Praxis.Basic
import Mathlib.Algebra.BigOperators.Intervals

/- Event time. Product formation, sale, payment and re-advance can have
   different dates. A cohort is never counted twice. `sold` is the originally
   embodied component of lots sold, NOT an individual firm's realized profit.
   The time convention is half-open: by cutoff n, events t < n have occurred. -/
noncomputable section
namespace Praxis.When
open Finset

def done (work : ℕ → ℝ) (n : ℕ) := ∑ t ∈ range n, work t
def beyond (need : ℝ) (work : ℕ → ℝ) (n : ℕ) := max (done work n-need) 0
def increment (need : ℝ) (work : ℕ → ℝ) (n : ℕ) :=
  beyond need work (n+1)-beyond need work n

theorem next (work : ℕ → ℝ) (n : ℕ) : done work (n+1) = done work n+work n :=
  sum_range_succ work n

-- Within one production spell, with a fixed value of labour power. We may
-- order the equivalent necessary and surplus portions for the calculation.
theorem at_work {work : ℕ → ℝ} {n : ℕ} (need : ℝ) (hw : 0 ≤ work n) :
    increment need work n = min (work n) (max (done work (n+1)-need) 0) := by
  unfold increment beyond
  rw [next]
  by_cases h : need ≤ done work n
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),min_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith : done work n-need ≤ 0),sub_zero]
    exact (min_eq_right (max_le (by linarith) hw)).symm

theorem no_work {work : ℕ → ℝ} {n : ℕ} (need : ℝ) (hw : work n = 0) :
    increment need work n = 0 := by
  simp [increment,beyond,next,hw]

theorem positive_iff {work : ℕ → ℝ} {n : ℕ} (need : ℝ) (hw : 0 ≤ work n) :
    0 < increment need work n ↔ 0 < work n ∧ need < done work (n+1) := by
  rw [at_work need hw,lt_min_iff,lt_max_iff]
  simp

theorem telescope {need : ℝ} (hn : 0 ≤ need) (work : ℕ → ℝ) (n : ℕ) :
    (∑ t ∈ range n, increment need work t) = beyond need work n := by
  induction n with
  | zero => simp [beyond,done,hn]
  | succ n ih => rw [sum_range_succ,ih,increment]; ring

-- The whole past production record can agree while all later uses differ.
theorem past {a b : ℕ → ℝ} {n : ℕ} (same : ∀ t < n, a t = b t) (need : ℝ) :
    beyond need a n = beyond need b n := by
  have e : done a n = done b n :=
    sum_congr rfl fun t ht => same t (mem_range.mp ht)
  rw [beyond,beyond,e]

-- A cohort stock is valued on one common basis. A change in valuation,
-- destruction or an actual return must be posted separately as an adjustment.
structure Log where
  workFormed : ℕ → ℝ
  sold : ℕ → ℝ
  collected : ℕ → ℝ
  assigned : ℕ → ℝ
  stock : ℕ → ℝ
  claim : ℕ → ℝ
  freeCash : ℕ → ℝ
  goods : ∀ t, stock (t+1) = stock t + workFormed t - sold t
  debt : ∀ t, claim (t+1) = claim t + sold t - collected t
  cash : ∀ t, freeCash (t+1) = freeCash t + collected t - assigned t

def openAmount (d : Log) (t : ℕ) := d.stock t+d.claim t+d.freeCash t

theorem one_post (d : Log) (t : ℕ) :
    openAmount d (t+1)+d.assigned t = openAmount d t+d.workFormed t := by
  rw [openAmount,openAmount,d.goods,d.debt,d.cash]
  ring

theorem no_double_count (d : Log) (n : ℕ) :
    openAmount d n + done d.assigned n =
      openAmount d 0 + done d.workFormed n := by
  induction n with
  | zero => simp [done]
  | succ n ih => rw [next,next]; linarith [one_post d n]

theorem no_creation_by_assignment (d : Log) (t : ℕ) (h : d.workFormed t = 0) :
    openAmount d t - openAmount d (t+1) = d.assigned t := by
  linarith [one_post d t]

theorem unsold (d : Log) (n : ℕ) :
    done d.sold n = done d.workFormed n ↔ d.stock n = d.stock 0 := by
  have h : d.stock n + done d.sold n = d.stock 0 + done d.workFormed n := by
    induction n with
    | zero => simp [done]
    | succ n ih => rw [next,next,d.goods]; linarith
  constructor <;> intro <;> linarith

-- Distinct dates for the four events, allowing even the same-date case.
def pulse (d : ℕ) (m : ℝ) (t : ℕ) := if t = d then m else 0
def passed (d : ℕ) (m : ℝ) (t : ℕ) := if d < t then m else 0

theorem tick (d t : ℕ) (m : ℝ) :
    passed d m (t+1) = passed d m t + pulse d m t := by
  rcases lt_trichotomy t d with h|h|h
  · simp [passed,pulse,h.ne,not_lt.mpr h.le,not_lt.mpr (Nat.succ_le_of_lt h)]
  · simp [passed,pulse,h]
  · simp [passed,pulse,h.ne',h,Nat.lt_succ_of_lt h]

def batch (make sale pay decide : ℕ) (m : ℝ) : Log where
  workFormed := pulse make m
  sold := pulse sale m
  collected := pulse pay m
  assigned := pulse decide m
  stock t := passed make m t-passed sale m t
  claim t := passed sale m t-passed pay m t
  freeCash t := passed pay m t-passed decide m t
  goods t := by rw [tick,tick]; ring
  debt t := by rw [tick,tick]; ring
  cash t := by rw [tick,tick]; ring

theorem order {m : ℝ} (hm : 0 ≤ m) {a b : ℕ} (h : a ≤ b) (t : ℕ) :
    0 ≤ passed a m t-passed b m t := by
  by_cases hb : b < t
  · simp [passed,hb,h.trans_lt hb]
  · simp only [passed,if_neg hb,sub_zero]
    split <;> simp [hm]

theorem timed {m : ℝ} (hm : 0 ≤ m) {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    let l := batch a b c d m
    (∀ t, 0 ≤ l.stock t ∧ 0 ≤ l.claim t ∧ 0 ≤ l.freeCash t) ∧
      l.workFormed a = m ∧ l.sold b = m ∧ l.collected c = m ∧ l.assigned d = m ∧
      ∀ t, a ≠ t → l.workFormed t = 0 := by
  intro l
  refine ⟨fun t => ⟨order hm hab t,order hm hbc t,order hm hcd t⟩,?_,?_,?_,?_,?_⟩
  · simp [l,batch,pulse]
  · simp [l,batch,pulse]
  · simp [l,batch,pulse]
  · simp [l,batch,pulse]
  · intro t ht; simp [l,batch,pulse,Ne.symm ht]

theorem different_futures :
    let fast := batch 0 1 1 2 4
    let slow := batch 0 3 4 5 4
    fast.workFormed = slow.workFormed ∧
    fast.stock 2 = 0 ∧ slow.stock 2 = 4 ∧
    fast.freeCash 2 = 4 ∧ slow.freeCash 2 = 0 ∧
    slow.claim 4 = 4 ∧ slow.freeCash 4 = 0 ∧
    fast.workFormed 2 = 0 ∧ slow.workFormed 5 = 0 ∧
    fast.assigned 2 = 4 ∧ slow.assigned 5 = 4 := by
  norm_num [batch,pulse,passed]

end Praxis.When
