import Praxis.Pressure
import Praxis.Circuits
import Praxis.Parts

/- There are no target prices in a book. The two sales figures are invoices
   for delivered output; the two amounts tied up need not be consumed costs.
   The orders law below is a sufficient test, not an existence assertion. -/
noncomputable section
namespace Praxis.Orders
open Filter Topology

structure Book where
  A : ℝ
  B : ℝ
  ka : ℝ
  kb : ℝ
  qa : ℝ
  qb : ℝ
  pa : ℝ
  pb : ℝ
  ha : 0 < A
  hb : 0 < B
  supply : 0 < qa ∧ 0 < qb
  covered : 0 ≤ ka ∧ ka ≤ A ∧ 0 ≤ kb ∧ kb ≤ B
  proceeds : 0 < A + (pa*qa-ka) + (B + (pb*qb-kb))

def Book.netA (b : Book) := b.pa*b.qa-b.ka
def Book.netB (b : Book) := b.pb*b.qb-b.kb
def Book.capital (b : Book) := b.A+b.B
def Book.pool (b : Book) := b.A+b.netA + (b.B+b.netB)
def Book.x (b : Book) := b.A/b.capital
-- Replace the unconsumed stock explicitly; this share is a proposal only.
def Book.u (b : Book) := (b.A+b.netA)/b.pool
def Book.gap (b : Book) := b.netA/b.A-b.netB/b.B
def Book.scale (b : Book) := b.pool*b.capital/(b.A*b.B)

theorem gap_from_orders (b : Book) : b.gap = b.scale*(b.u-b.x) := by
  have ha := b.ha
  have hb := b.hb
  have hc : 0 < b.capital := add_pos ha hb
  have hp : 0 < b.pool := b.proceeds
  unfold Book.gap Book.scale Book.u Book.x
  field_simp
  unfold Book.capital Book.pool
  ring

-- Price error measured per unit of capital, without assuming equal rates.
theorem price_error (b : Book) (M : ℝ) (hm : b.netA+b.netB=M) :
    (b.pa - (b.ka+M*b.A/b.capital)/b.qa)*b.qa/b.A = b.B/b.capital*b.gap ∧
    (b.pb - (b.kb+M*b.B/b.capital)/b.qb)*b.qb/b.B = -(b.A/b.capital)*b.gap := by
  have ha := b.ha
  have hb := b.hb
  have hc : 0 < b.capital := add_pos ha hb
  obtain ⟨hqa,hqb⟩ := b.supply
  rw [← hm, Book.gap]
  constructor <;> field_simp <;> unfold Book.capital Book.netA Book.netB <;> ring

-- Equalisation plus the second aggregate constraint determines per-unit
-- production prices; the converse is checked, not used to set the bids.
theorem production_prices (b : Book) (M : ℝ) (hm : b.netA+b.netB=M) :
    b.gap = 0 ↔
      b.pa = (b.ka + M*b.A/b.capital)/b.qa ∧
      b.pb = (b.kb + M*b.B/b.capital)/b.qb := by
  have h := Parts.equal_rate_split_iff (π := b.netA) (g := b.netB) (M := M) b.ha b.hb
  rw [and_iff_right hm] at h
  rw [Book.gap, sub_eq_zero, h, eq_div_iff b.supply.1.ne', eq_div_iff b.supply.2.ne']
  unfold Book.netA Book.netB Book.capital
  constructor <;> intro h <;> constructor <;> linarith

-- How much of the proposal is executed is measured after financing and
-- delivery. An upper bound on changes of both order books must be justified
-- independently. No lower bound on a constant switching coefficient is used.
structure Response (b c : Book) (floor elasticity : ℝ) : Prop where
  executed : ∃ f : ℝ, floor ≤ f ∧ f ≤ 1 ∧ c.x-b.x = f*(b.u-b.x)
  orders : |c.u-b.u| ≤ elasticity*|c.x-b.x|

-- Suppose buyers have signed base orders and separate capacity-contingent
-- orders for A.  In the one-turnover case these are actual invoice amounts;
-- with fixed assets the amount carried forward is included in each book.
-- H is an independently specified total, not a residual price for B.
theorem contracted {b c : Book} {d e H base extra : ℝ}
    (hp : 0 < H) (hn : 0 ≤ extra) (small : extra ≤ e*H)
    (orders : ∀ j ∈ ({b,c} : Set Book), j.pool = H ∧
      j.A + j.netA = base + extra*j.x)
    (exec : ∃ f : ℝ, d ≤ f ∧ f ≤ 1 ∧ c.x-b.x = f*(b.u-b.x)) :
    Response b c d e := by
  obtain ⟨hb,ib⟩ := orders b (by simp)
  obtain ⟨hc,ic⟩ := orders c (by simp)
  refine ⟨exec,?_⟩
  rw [Book.u, Book.u, hb, hc, ib, ic, ← sub_div, add_sub_add_left_eq_sub,
    ← mul_sub, abs_div, abs_mul, abs_of_nonneg hn, abs_of_pos hp, div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right small (abs_nonneg _)).trans_eq (by ring)

theorem one_step {b c : Book} {d e : ℝ} (hd : 0 < d) (he : e < 1)
    (h : Response b c d e) :
    |c.u-c.x| ≤ (1-d*(1-e))*|b.u-b.x| := by
  obtain ⟨f,hf,hu,hx⟩ := h.executed
  have hnew : b.u-c.x = (1-f)*(b.u-b.x) := by linarith
  have horder := h.orders
  rw [hx,abs_mul,abs_of_pos (hd.trans_le hf)] at horder
  calc
    _ ≤ |c.u-b.u| + |b.u-c.x| := abs_sub_le _ _ _
    _ ≤ e*(f*|b.u-b.x|) + (1-f)*|b.u-b.x| := by
      rw [hnew,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
      exact add_le_add_right horder _
    _ = (1-f*(1-e))*|b.u-b.x| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr he.le)) _) (abs_nonneg _)

theorem equalize {b : ℕ → Book} {d e C : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    (he : 0 ≤ e) (hl : e < 1) (hc : ∀ t, |(b t).scale| ≤ C)
    (h : ∀ t, Response (b t) (b (t+1)) d e) :
    Tendsto (fun t => (b t).gap) atTop (𝓝 0) := by
  let a := 1-d*(1-e)
  have ha : 0 ≤ a := sub_nonneg.mpr (mul_le_one₀ hu (sub_nonneg.mpr hl.le)
    (by linarith))
  have small : a < 1 := sub_lt_self _ (mul_pos hd (sub_pos.mpr hl))
  have bound (t : ℕ) : |(b t).u-(b t).x| ≤ a^t*|(b 0).u-(b 0).x| := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ',mul_assoc]
      exact (one_step hd hl (h t)).trans (mul_le_mul_of_nonneg_left ih ha)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha small).mul_const
    |(b 0).u-(b 0).x|).const_mul C
  apply squeeze_zero (fun n => dist_nonneg) _ (by simpa only [zero_mul,mul_zero] using ht :
    Tendsto (fun n : ℕ => C * (a^n*|(b 0).u-(b 0).x|)) atTop (𝓝 0))
  intro n
  rw [Real.dist_eq,sub_zero,gap_from_orders,abs_mul]
  exact mul_le_mul (hc n) (bound n) (abs_nonneg _) ((abs_nonneg _).trans (hc n))

theorem production_limit {b : ℕ → Book} {m : ℕ → ℝ}
    (hm : ∀ t, (b t).netA+(b t).netB=m t)
    (h : Tendsto (fun t => (b t).gap) atTop (𝓝 0)) :
    Tendsto (fun t => ((b t).pa - ((b t).ka + m t*(b t).A/(b t).capital)/(b t).qa)
      * (b t).qa/(b t).A) atTop (𝓝 0) ∧
    Tendsto (fun t => ((b t).pb - ((b t).kb + m t*(b t).B/(b t).capital)/(b t).qb)
      * (b t).qb/(b t).B) atTop (𝓝 0) := by
  have ratio (j : Book) : |j.B/j.capital| ≤ 1 ∧ |j.A/j.capital| ≤ 1 := by
    have hc : 0 < j.capital := add_pos j.ha j.hb
    rw [abs_of_pos (div_pos j.hb hc),abs_of_pos (div_pos j.ha hc),
      div_le_iff₀ hc, div_le_iff₀ hc, Book.capital]
    constructor <;> linarith [j.ha,j.hb]
  rw [tendsto_iff_dist_tendsto_zero] at h
  constructor <;> apply tendsto_iff_dist_tendsto_zero.mpr <;>
    refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) h
  · rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,(price_error _ _ (hm t)).1,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ratio _).1
  · rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,(price_error _ _ (hm t)).2,abs_mul,abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (ratio _).2

-- Cross-check the *old* one-turnover example under any signed extra flow.
theorem signed_plan {p : ℝ} (hp : Circuits.Region p) (β : ℝ) :
    (Material.X + β * (p*(1-p)*Circuits.gain p))/Material.G p - p =
      (1+β)*(Material.X/Material.G p-p) := by
  have hg := (Circuits.bounds hp).2.2.2
  rw [(Circuits.signal hp).1]
  field_simp
  ring

-- Same initial orders, same switch and BOTH totals. Replacing a fixed
-- expenditure ceiling by the old A price reverses the one-step comparison.
def alternate (p : ℝ) : Social.Period Bool :=
  { Circuits.record p with
    X := fun i => if i then Material.G p - 6 / 5 * Material.A p else 6 / 5 * Material.A p }

theorem feedback_reversal :
    let p := Circuits.actual (2/5) (1/5) (1/5)
    (alternate (2/5)).X = (Circuits.record (2/5)).X ∧
    Social.Admitted (Circuits.record p) ∧ Social.Admitted (alternate p) ∧
    0 < Circuits.gain p ∧ Circuits.gain p < Circuits.gain (2/5) ∧
    Circuits.gain (2/5) < Social.profit (alternate p) false / p -
      Social.profit (alternate p) true / (1-p) := by
  dsimp only
  rw [Circuits.stopped.2.2,Circuits.stopped.2.1]
  refine ⟨?_,Circuits.admitted _,?_,?_,?_,?_⟩
  · funext i
    cases i <;> norm_num [alternate,Circuits.record,Material.G,Material.A,Material.B,
      Material.X,Material.Y]
  · constructor <;> rw [Fintype.sum_bool,Fintype.sum_bool] <;>
      norm_num [alternate,Circuits.record,Social.profit,Social.M,Social.W,Material.G,
        Material.A,Material.B,Material.firstNeed,Material.secondNeed]
  all_goals norm_num [alternate,Circuits.record,Social.profit,Material.G,Material.A,
    Material.B,Circuits.gain,Circuits.left,Circuits.right,Material.X,Material.Y]

end Praxis.Orders
