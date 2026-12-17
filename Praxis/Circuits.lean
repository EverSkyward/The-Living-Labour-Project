import Praxis.Social
import Praxis.Material
import Praxis.Tail
import Mathlib.Data.Real.Sqrt

/- Historical scalar benchmark: no durable capital, no buyer or crew formation.
   Both capacities are supplied from outside. Bids have to be funded independently. The aggregate
   equalities are restrictions on admissible examples, not clearing algorithms.
   There is no target share or economy-wide rate in a firm's operation. -/
noncomputable section
namespace Praxis.Circuits
open Material Filter Topology

def record (p : ℝ) : Social.Period Bool where
  c i := if i then secondNeed p else firstNeed p
  n i := if i then (1-p)/2 else p/4
  l i := if i then 1-p else p/2
  k i := if i then 1-p else p
  X i := if i then Y p else X

theorem admitted (p : ℝ) : Social.Admitted (record p) := by
  constructor <;> rw [Fintype.sum_bool,Fintype.sum_bool] <;>
    norm_num [Social.W,Social.profit,Social.M,record,firstNeed,secondNeed,X,Y] <;> ring

-- One market rule: the highest uniform quote at which guaranteed funds
-- buy the offered lot. Its use requires actual binding whole-lot orders.
theorem auction {funds lot : ℝ} (hf : 0 < funds) (hl : 0 < lot) :
    IsGreatest {price : ℝ | 0 ≤ price ∧ price * lot ≤ funds} (funds/lot) ∧
      (∀ x, 0 < x → (funds/x < lot ↔ funds/lot < x)) := by
  refine ⟨⟨⟨(div_pos hf hl).le,(div_mul_cancel₀ _ hl.ne').le⟩,
    fun _ hx => (le_div_iff₀ hl).mpr hx.2⟩,fun x hx => ?_⟩
  rw [div_lt_iff₀ hx,div_lt_iff₀ hl,mul_comm]

def left (p : ℝ) := X/p - 1
def right (p : ℝ) := Y p/(1-p) - 1
def gain (p : ℝ) := left p - right p
def move (p : ℝ) := p*(1-p)*gain p/20
def plan (p : ℝ) := (X + move p)/(X + move p + (Y p - move p))
def actual (p m h : ℝ) := min (plan p) (p + min m h)

-- This number is introduced *after* the trading rule.
def q := 3 - Real.sqrt (33/5)

theorem root : 43/100 < q ∧ q < 11/25 ∧ q * G q = X := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33/5)
  have hp := Real.sqrt_nonneg (33/5)
  unfold q G A B X
  refine ⟨?_,?_,?_⟩ <;> nlinarith

def Region (p : ℝ) := 2/5 ≤ p ∧ p ≤ q

theorem bounds {p : ℝ} (h : Region p) : 0 < p ∧ p ≤ 11/25 ∧ 0 < 1-p ∧ 0 < G p := by
  obtain ⟨l,u⟩ := h
  unfold G A B
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [root.2.1]

theorem signal {p : ℝ} (h : Region p) :
    p*(1-p)*gain p = X-p*G p ∧
      X-p*G p = (q-p)*(6-q-p)/4 := by
  obtain ⟨l,_,r,_⟩ := bounds h
  constructor
  · rw [← sales_eq_output]
    unfold gain left right
    field_simp; ring
  · rw [← root.2.2]
    unfold G A B; ring

theorem comparison {p : ℝ} (h : Region p) :
    q-p ≤ gain p ∧ gain p ≤ 10*(q-p) := by
  obtain ⟨l,u,r,_⟩ := bounds h
  have hg := (signal h).1.trans (signal h).2
  have hn := sub_nonneg.mpr h.2
  have lv : p*(1-p) ≤ (6-q-p)/4 := by nlinarith [root.2.1,sq_nonneg p]
  have uv : (6-q-p)/4 ≤ 10*(p*(1-p)) := by nlinarith [root.1,h.1]
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos l r)
    rw [hg,mul_comm (q-p)]
    linarith only [mul_le_mul_of_nonneg_right lv hn]
  · apply le_of_mul_le_mul_left _ (mul_pos l r)
    rw [hg,mul_comm (q-p),← mul_assoc,mul_comm (p*(1-p))]
    linarith only [mul_le_mul_of_nonneg_right uv hn]

theorem average (p : ℝ) (h : Region p) : left p = right p ↔ p = q := by
  obtain ⟨l,u⟩ := comparison h
  unfold gain at l u
  constructor <;> intro <;> linarith [h.2]

theorem center_profit :
    left q = q/4 + (1-q)/2 ∧ right q = q/4 + (1-q)/2 ∧ 1 < P q ∧ R q < 1 := by
  have h : Region q := ⟨by linarith [root.1],le_rfl⟩
  have hr := (average q h).mpr rfl
  have he : left q = q/4+(1-q)/2 := by
    rw [left,← root.2.2,mul_div_cancel_left₀ _ (bounds h).1.ne']
    unfold G A B; ring
  exact ⟨he,hr.symm.trans he,prices_on_lower_interval h.1 root.2.1.le⟩

theorem intention {p : ℝ} (h : Region p) :
    (q-p)/2 ≤ plan p - p ∧ plan p ≤ q ∧ q-plan p ≤ (q-p)/20 := by
  obtain ⟨_,u,_,hg⟩ := bounds h
  have e : (plan p - p)*G p = (q-p)*(21*(6-q-p)/80) := by
    rw [plan,show X+move p+(Y p-move p) = G p by linarith [sales_eq_output p],
      sub_mul,div_mul_cancel₀ _ hg.ne',move,(signal h).1]
    linarith [(signal h).2]
  have e₁ : 19/20*G p ≤ 21*(6-q-p)/80 := by
    unfold G A B; linarith [root.2.1,h.1]
  have e₂ : 21*(6-q-p)/80 ≤ G p := by
    unfold G A B; linarith [root.1,h.1]
  have hl : (q-p)*(19/20) ≤ plan p - p := by
    apply le_of_mul_le_mul_right _ hg
    rw [e,mul_assoc]
    exact mul_le_mul_of_nonneg_left e₁ (sub_nonneg.mpr h.2)
  have hu : plan p-p ≤ q-p := by
    apply le_of_mul_le_mul_right _ hg
    rw [e]
    exact mul_le_mul_of_nonneg_left e₂ (sub_nonneg.mpr h.2)
  refine ⟨?_,?_,?_⟩ <;> linarith [h.2]

-- h is an externally supplied bound in equivalent shares.
def Feasible (p m h z : ℝ) := p ≤ z ∧ z ≤ plan p ∧
  specialNeed z ≤ specialSupply p m ∧ z/2 ≤ (p+h)/2

theorem dispatch {p m h : ℝ} (hp : Region p) (hm : 0 ≤ m) (hh : 0 ≤ h) :
    IsGreatest {z | Feasible p m h z} (actual p m h) ∧ Region (actual p m h) := by
  obtain ⟨a₀,b₀,_⟩ := intention hp
  have ha : p ≤ actual p m h :=
    le_min (by linarith [hp.2]) (le_add_of_nonneg_right (le_min hm hh))
  have hb : actual p m h ≤ plan p := min_le_left _ _
  have hc : actual p m h ≤ p+min m h := min_le_right _ _
  refine ⟨⟨⟨ha,hb,?_,?_⟩,?_⟩,hp.1.trans ha,hb.trans b₀⟩
  · unfold specialNeed specialSupply
    linarith [min_le_left m h]
  · linarith [min_le_right m h]
  · rintro z ⟨_,hz,hz₁,hz₂⟩
    unfold specialNeed specialSupply at hz₁
    exact le_min hz (by rw [← sub_le_iff_le_add']; exact le_min (by linarith) (by linarith))

theorem settlement {p m h : ℝ} (hp : Region p) (hm : 0 ≤ m) (hu : m ≤ 1/5)
    (hh : 0 ≤ h) :
    let z := actual p m h
    Social.Admitted (record p) ∧ IsGreatest {y | Feasible p m h y} z ∧
    specialNeed z ≤ specialSupply p m ∧ specialSupply p m ≤ a p z ∧
    a p z ≤ A p ∧ b p z ≤ B p ∧
    a p z + b p z = C z ∧ P p*a p z + R p*b p z = C z ∧
    P p*(A p-a p z)+R p*(B p-b p z) = (z/4+(1-z)/2)+(p/4+(1-p)/2) ∧
    firstNeed z + z/2 = A z ∧ secondNeed z + (1-z) = B z := by
  intro z
  obtain ⟨hi,hz⟩ := dispatch hp hm hh
  have hp' : p ≤ 1/2 := by linarith [(bounds hp).2.1]
  have hz' : z ≤ 1/2 := by unfold z; linarith [(bounds hz).2.1]
  have ha : 0 < A p := by unfold A; linarith [hp.1]
  have hb : 0 < B p := by unfold B; linarith
  obtain ⟨_,hA,_,hB⟩ := purchase_bounds hp.1 hp' hz.1 hz'
  obtain ⟨hvol,hcash⟩ := purchase_equations (z := z) hp.1 hp'
  obtain ⟨hl,hr,_⟩ := physical_reproduction z
  refine ⟨admitted p,hi,hi.1.2.2.1,(special_supply_bounds hp.1 hp' hz.1 hz' hm hu).2.2,
    hA,hB,hvol,hcash,?_,hl,hr⟩
  have hl' : P p * A p = X := div_mul_cancel₀ _ ha.ne'
  have hr' : R p * B p = Y p := div_mul_cancel₀ _ hb.ne'
  change P p*a p z + R p*b p z = C z at hcash
  unfold C firstNeed secondNeed at hcash
  unfold X at hl'
  unfold Y at hr'
  linarith

def path (m h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2/5
  | n+1 => actual (path m h n) (m n) (h n)

theorem always {m h : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n) (hh : ∀ n, 0 ≤ h n) (n : ℕ) :
    Region (path m h n) := by
  induction n with
  | zero => exact ⟨le_rfl,by rw [path]; linarith [root.1]⟩
  | succ n ih => exact (dispatch ih (hm n) (hh n)).2

theorem law {m h : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n) (hh : ∀ n, 0 ≤ h n) :
    Tendsto (fun n => gain (path m h n)) atTop (𝓝 0) ↔
      Tail.Enough (path m h) (fun n => min (m n) (h n)) q := by
  have hr := always hm hh
  have ht := Tail.exact_iff (x := path m h) (q := q) (f := fun n => plan (path m h n))
    (fun n => le_min (hm n) (hh n)) (fun n => (hr n).2)
    (fun n => ⟨(intention (hr n)).1,(intention (hr n)).2.1⟩) (fun _ => rfl)
  rw [← ht]
  have he (n : ℕ) := comparison (hr n)
  constructor
  · intro hg
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hg
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hr n).2)]
    exact (he n).1
  · intro hv
    have hl : Tendsto (fun n => 10*(q-path m h n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := q) |>.sub hv).const_mul 10
    exact squeeze_zero (fun n => (sub_nonneg.mpr (hr n).2).trans (he n).1)
      (fun n => (he n).2) hl

theorem stopped : actual (2/5) 0 (1/5) = 2/5 ∧
    gain (2/5) = 1/6 ∧ actual (2/5) (1/5) (1/5) = 43/100 := by
  norm_num [actual,plan,move,gain,left,right,X,Y,min_def]

end Praxis.Circuits
