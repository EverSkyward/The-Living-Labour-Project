import Praxis.Workshop
import Praxis.Machinery

/- The three independent order books in production.py. Whole batches only.
   The hypothesis "all sold" is discharged for a particular recurring market
   below, never by using aggregate value to set the last buyer's spending. -/
noncomputable section
namespace Praxis.Reproduction

-- Index by product: grain, ovens, bread. Each crew completes one run.
def byGood (a b c : ℝ) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

private theorem total (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
  rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem third (a b c : ℝ) : byGood a b c 2 = c := by
  rw [byGood,if_neg (by decide),if_neg (by decide)]

-- Input deliveries from earlier runs cost 1 per kg and 16 per oven.
-- Reproduction values are 4/3 and 14. The two wedges offset at this recipe.
def sold (farms smiths runs wa wo wb price : ℝ) : Social.Period (Fin 3) where
  c := byGood 0 0 (runs * (2*(4/3)+14/3))
  n := byGood (farms*wa) (smiths*wo) (runs*wb)
  l := byGood (farms*16) (smiths*14) (runs*16)
  k := byGood (farms*wa) (smiths*wo) (runs*(2+16/3+wb))
  X := byGood (farms*12) (smiths*16) (runs*3*price)

theorem price_test (a o n wa wo wb p : ℝ) :
    Social.Admitted (sold a o n wa wo wb p) ↔
      (3*p-70/3)*n + 2*o = 4*a := by
  rw [Social.test]
  simp only [total,sold,Social.W,Social.gap,third]
  norm_num [byGood]
  constructor
  · intro h; linarith
  · intro h; constructor <;> linarith

-- Expanding runs without the right complement of inputs can violate the
-- second aggregate even when gross prices still clear at total value.
theorem input_test {d : Social.Period (Fin 3)} {kg wear : ℝ}
    (h : ∑ i, d.X i = ∑ i, Social.W d i)
    (hg : ∑ i, Social.gap d i = (1-4/3)*kg + (16-14)*wear/3) :
    Social.Admitted d ↔ kg = 2*wear := by
  rw [Social.test, and_iff_right h, hg]
  constructor <;> intro e <;> linarith

structure Stock where
  last : ℕ
  middle : ℕ
  first : ℕ
  grain : Workshop.Quantity .grain

def Stock.runs (s : Stock) := s.last+s.middle+s.first
def next (s : Stock) (tools : Workshop.Quantity .oven) (kg : Workshop.Quantity .grain) :
    Stock := ⟨s.middle,s.first,tools.units,kg⟩

theorem expansion (s : Stock) (q : Workshop.Quantity .oven) (kg : Workshop.Quantity .grain) :
    s.runs < (next s q kg).runs ↔ s.last < q.units := by
  unfold Stock.runs next
  dsimp
  omega

def regular (u : ℕ) : Stock := ⟨u,u,u,⟨6*u⟩⟩
def gross (u : ℝ) : Fin 3 → ℝ := byGood (9*u) (12*u) (78*u)

-- Workers spend the payroll, owners their dividends. Each buyer must be
-- funded separately. The age structure (not just a monetary sum) returns.
def clears (u : ℕ) (workers owners : ℝ) : Prop :=
  5*(u:ℝ) + 8*(5*u) ≤ workers ∧ (u:ℝ)+8*(4*u) ≤ owners ∧
  6*u + 5*u + u = 12*u ∧ 5*u+4*u = 3*(regular u).runs

theorem recurring (u : ℕ) (hu : 0 < u) :
    let d := sold u u (regular u).runs 9 12 8 8
    let M := ∑ i, Social.M d i
    clears u (∑ i, d.n i) (∑ i, Social.profit d i) ∧
    (regular u).grain.units = 2*(regular u).runs ∧
    next (regular u) ⟨u⟩ ⟨6*u⟩ = regular u ∧
    Social.Admitted d ∧ M = 33*u ∧
    ∑ i, gross u i = 99*u ∧
    ∀ i, Social.profit d i / gross u i = M / (∑ j, gross u j) := by
  have hp : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  dsimp only
  refine ⟨?_,?_,rfl,?_,?_,?_,?_⟩
  · simp only [clears,total,Social.profit,sold,third]
    norm_num [byGood,regular,Stock.runs]
    repeat' first | constructor | linarith
  · simp only [regular,Stock.runs]; omega
  · rw [price_test]
    simp only [regular,Stock.runs,Nat.cast_add]
    ring
  · simp only [total,Social.M,sold,third]
    norm_num [byGood,regular,Stock.runs]
    ring
  · simp only [total,gross,third]
    norm_num [byGood]
    ring
  · intro i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl|rfl|rfl <;>
      simp only [total,gross,Social.profit,Social.M,sold,third] <;>
      norm_num [byGood,regular,Stock.runs] <;>
      field_simp <;> ring

-- An alternative bread quotation during expansion; no "residual buyer".
theorem expanding_books (n : ℕ) :
    Social.Admitted (sold 1 2 n 9 12 8 (70/9)) ∧
    (0 < n → ¬ Social.Admitted (sold 1 2 n 9 12 8 8)) := by
  rw [price_test, price_test]
  exact ⟨by ring,fun hn h => by linarith [show 0 < (n:ℝ) by exact_mod_cast hn]⟩

theorem missed_order {u : ℕ} {money : ℝ} (h : money < 33*(u:ℝ)) :
    ¬ clears u (45*u) money := by
  intro hh
  linarith [hh.2.1]

-- Order matters: the owners must pay for their loaves and grain BEFORE
-- they can draw today's dividend. Work, food and equipment are distinct.
open Payments
inductive Party where
  | farm | shop | bake | workers | owners
  deriving DecidableEq
open Party

def opening (u : ℕ) (money : ℝ) : Balance Party
  | farm => 9*u
  | shop => 12*u
  | bake => 24*u
  | workers => 0
  | owners => money

def bills (u : ℕ) : List (Transfer Party) :=
  let pay (a b : Party) (k : ℕ) : Transfer Party := ⟨a,b,(k:ℝ)*u,by positivity⟩
  [pay farm workers 9, pay shop workers 12, pay bake workers 24,
   pay workers bake 40, pay owners bake 32, pay bake shop 16,
   pay bake farm 6, pay workers farm 5, pay owners farm 1,
   pay farm owners 3, pay shop owners 4, pay bake owners 26]

set_option maxHeartbeats 1000000 in
theorem cash_cycle (u : ℕ) (money : ℝ) :
    (CanPostAll (opening u money) (bills u) ↔ 33*(u:ℝ) ≤ money) ∧
    postAll (opening u money) (bills u) = opening u money := by
  have hu : 0 ≤ (u:ℝ) := Nat.cast_nonneg u
  constructor
  · simp [CanPostAll,CanPay,post,bills,opening]
    constructor
    · intro h; linarith
    · intro h; repeat' first | constructor | linarith
  · funext i
    cases i <;> simp [postAll,post,bills,opening] <;> ring

-- This oven, unlike Machinery.fixture, costs 16 and is reproduced in 7 hours.
def ovenJob : Machinery.Job :=
  { Machinery.fixture with
    build := ⟨7⟩
    purchase := ⟨16⟩
    physical := by norm_num [Machinery.fixture]
    payments := by norm_num [Machinery.fixture] }

def repeatBills (u : ℕ) : ℕ → List (Transfer Party)
  | 0 => []
  | n+1 => bills u ++ repeatBills u n

private theorem append_iff (x : Balance Party) (l r : List (Transfer Party)) :
    CanPostAll x (l ++ r) ↔ CanPostAll x l ∧ CanPostAll (postAll x l) r := by
  induction l generalizing x with
  | nil => simp [CanPostAll,postAll]
  | cons a l ih => simp only [List.cons_append,CanPostAll,postAll,ih,and_assoc]

theorem reproducible (u : ℕ) (hu : 0 < u) (money : ℝ) :
    let s := regular u
    let d := sold u u s.runs 9 12 8 8
    ovenJob.savesLabour ∧ ovenJob.cutsOutlay ∧
    Workshop.feasible s.runs s.grain ⟨s.runs⟩ 8 4 8 s.runs ∧
    next s ⟨u⟩ ⟨6*u⟩ = s ∧ Social.Admitted d ∧
    ((∀ n, CanPostAll (opening u money) (repeatBills u n)) ↔ 33*(u:ℝ) ≤ money) := by
  obtain ⟨_,grain,returns,totals,_⟩ := recurring u hu
  refine ⟨?_,?_,?_,returns,totals,?_⟩
  · norm_num [Machinery.saving_iff,Machinery.Job.embodied,Machinery.Job.displacedWork,
      ovenJob,Machinery.fixture,Living.fresh]
  · norm_num [Machinery.quote_iff,ovenJob,Machinery.fixture]
  · rw [Workshop.run_capacity (by norm_num : (0:ℝ) ≤ 8),grain]
    simp; norm_num
  · obtain ⟨threshold,back⟩ := cash_cycle u money
    constructor
    · intro h
      exact threshold.mp ((append_iff _ _ _).mp (h 1)).1
    · intro h n
      induction n with
      | zero => trivial
      | succ n ih =>
        rw [repeatBills,append_iff,back]
        exact ⟨threshold.mpr h,ih⟩

end Praxis.Reproduction
