import Praxis.Orders

/- A deliberately small case of mobile service teams. Durables, default
   and indivisible shifts belong to the separate Reproduction experiment.
   Two client groups post whole-lot spending commitments before settlement.
   No price or rate of profit is passed into the orders or the hiring rule. -/
noncomputable section
namespace Praxis.Receipts
open Filter Topology

-- x and 1-x purchase different amounts of work; the services are not added.
def a (x : ℝ) := 2*x
def b (x : ℝ) := 3*(1-x)
def wa (x : ℝ) := 1/2 + x/4
def wb (x : ℝ) := 1/4 + (1-x)/4
def oa (x : ℝ) := x/2
def ob (_ : ℝ) : ℝ := 1/2
def X (x : ℝ) := wa x + oa x
def Y (x : ℝ) := wb x + ob x
def P (x : ℝ) := X x / a x
def R (x : ℝ) := Y x / b x
def r (x : ℝ) := (X x-x)/x
def s (x : ℝ) := (Y x-(1-x))/(1-x)

def book (x : ℝ) : Social.Period Bool where
  c _ := 0
  n i := if i then 1-x else x
  l i := if i then b x/2 else a x
  k i := if i then 1-x else x
  X i := if i then Y x else X x

def Inside (x : ℝ) := 1/3 ≤ x ∧ x ≤ 1/2

theorem funded {x : ℝ} (h : Inside x) :
    wa x + wb x = 1 ∧ oa x + ob x ≤ 1 ∧
    (1 - (oa x + ob x)) + ((X x-x)+(Y x-(1-x))) = 1 ∧
    Social.Admitted (book x) := by
  refine ⟨by unfold wa wb; ring,?_,?_,?_⟩
  · unfold oa ob; linarith [h.2]
  · unfold X Y wa wb oa ob; ring
  · constructor <;> rw [Fintype.sum_bool,Fintype.sum_bool] <;>
      simp only [Social.M,Social.profit,Social.W,book,X,Y,wa,wb,oa,ob,a,b] <;>
      norm_num <;> ring

theorem trading {x : ℝ} (h : Inside x) :
    IsGreatest {p : ℝ | 0 ≤ p ∧ p*a x ≤ X x} (P x) ∧
    IsGreatest {p : ℝ | 0 ≤ p ∧ p*b x ≤ Y x} (R x) := by
  have lo := h.1
  have hi := h.2
  exact ⟨(Circuits.auction (funds := X x) (lot := a x)
    (by unfold X wa oa; linarith) (by unfold a; linarith)).1,
    (Circuits.auction (funds := Y x) (lot := b x)
    (by unfold Y wb ob; linarith) (by unfold b; linarith)).1⟩

def extra (x β : ℝ) := β*(x*(1-x)*(r x-s x))
def plan (x β : ℝ) := (X x + extra x β)/(X x+Y x)
def path (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1/3
  | n+1 => plan (path β n) (β n)

-- The fixed point is recovered by comparing actual orders with advances.
theorem signal {x : ℝ} (h : Inside x) :
    x*(1-x)*(r x-s x) = (1/2-x)*(1+x/2) := by
  have hx : 0 < x := by linarith [h.1]
  have hy : 0 < 1-x := by linarith [h.2]
  unfold r s X Y wa wb oa ob
  field_simp
  ring

-- Budget-neutral substitution by workers between the two services, with
-- the owners' orders unchanged. No aggregate residual enters either bid.
def moreA (x : ℝ) := wa x + 2*(x-1/3)
def lessB (x : ℝ) := wb x - 2*(x-1/3)
def substituted (x : ℝ) : Social.Period Bool :=
  { book x with
    X := fun i => if i then lessB x + ob x else moreA x + oa x }

theorem substitution_funded {x : ℝ} (h : Inside x) :
    0 ≤ moreA x ∧ 0 ≤ lessB x ∧ moreA x + lessB x = 1 ∧
    Social.Admitted (substituted x) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold moreA wa; linarith [h.1]
  · unfold lessB wb; linarith [h.2]
  · unfold moreA lessB wa wb; ring
  · constructor <;> rw [Fintype.sum_bool,Fintype.sum_bool] <;>
      norm_num [Social.M,Social.profit,Social.W,substituted,book,moreA,lessB,wa,wb,oa,ob,a,b] <;>
      ring

def gap (d : Social.Period Bool) (x : ℝ) :=
  Social.profit d false / x - Social.profit d true / (1-x)

theorem opposite_feedback :
    let x : ℝ := 1/3
    let y := plan x 0
    (substituted x).X = (book x).X ∧ y = 9/20 ∧ Inside y ∧
    Social.Admitted (book y) ∧ Social.Admitted (substituted y) ∧
    0 < gap (book y) y ∧ gap (book y) y < gap (book x) x ∧
    gap (book x) x < gap (substituted y) y := by
  dsimp only
  have h : Inside (plan (1/3) 0) := by norm_num [Inside,plan,X,Y,wa,wb,oa,ob,extra]
  refine ⟨?_,?_,h,(funded h).2.2.2,(substitution_funded h).2.2.2,?_,?_,?_⟩
  · funext i; cases i <;> norm_num [substituted,book,moreA,lessB,X,Y,wa,wb,oa,ob]
  all_goals norm_num [gap,Social.profit,substituted,book,moreA,lessB,plan,X,Y,wa,wb,oa,ob,extra]

theorem movement {x β : ℝ} (h : Inside x) (hl : 0 ≤ β) (hu : β ≤ 1/3) :
    (1/2-x)/2 ≤ plan x β-x ∧ plan x β ≤ 1/2 := by
  have hp : 0 < X x+Y x := by unfold X Y wa wb oa ob; linarith [h.1]
  have eq : (plan x β-x)*(X x+Y x) = (1/2-x)*((1+β)*(1+x/2)) := by
    rw [sub_mul,plan,div_mul_cancel₀ _ hp.ne',extra,signal h]
    unfold X Y wa wb oa ob; ring
  have lo : (X x+Y x)/2 ≤ (1+β)*(1+x/2) := by
    unfold X Y wa wb oa ob
    nlinarith [h.1]
  have hi : (1+β)*(1+x/2) ≤ X x+Y x := by
    unfold X Y wa wb oa ob
    nlinarith [h.2]
  have nn := sub_nonneg.mpr h.2
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left lo nn]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [eq,mul_le_mul_of_nonneg_left hi nn]

-- The transfer can be paid by B. Both accounts can then return money
-- to owners and re-advance a full unit, without borrowing from the future.
theorem settlement {x β : ℝ} (h : Inside x) (hl : 0 ≤ β) (hu : β ≤ 1/3) :
    let z := plan x β
    0 ≤ extra x β ∧ extra x β ≤ Y x ∧
    z ≤ X x + extra x β ∧ 1-z ≤ Y x-extra x β ∧
    (X x+extra x β-z) + (Y x-extra x β-(1-z)) = oa x+ob x := by
  dsimp only
  have lo := h.1
  have hi := h.2
  have mz := movement h hl hu
  have he : 0 ≤ extra x β := by
    rw [extra,signal h]
    exact mul_nonneg hl (mul_nonneg (sub_nonneg.mpr hi) (by linarith))
  have hp : 1 ≤ X x+Y x := by unfold X Y wa wb oa ob; linarith
  have hz : plan x β * (X x+Y x) = X x+extra x β :=
    div_mul_cancel₀ _ (by linarith : X x+Y x ≠ 0)
  have enough := mul_le_mul_of_nonneg_left hp (by linarith [mz.2] : 0 ≤ 1-plan x β)
  refine ⟨he,by nlinarith [mz.2],?_,by nlinarith,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hp (by linarith [mz.1] : 0 ≤ plan x β)]
  · unfold X Y wa wb oa ob; ring

theorem stays {β : ℕ → ℝ} (h : ∀ n, 0 ≤ β n ∧ β n ≤ 1/3) (n : ℕ) :
    Inside (path β n) := by
  induction n with
  | zero => norm_num [Inside,path]
  | succ n ih =>
    rw [path]
    obtain ⟨lo,hi⟩ := movement ih (h n).1 (h n).2
    exact ⟨by linarith [ih.1,ih.2],hi⟩

theorem share_limit {β : ℕ → ℝ} (h : ∀ n, 0 ≤ β n ∧ β n ≤ 1/3) :
    Tendsto (path β) atTop (𝓝 (1/2)) := by
  have step (n : ℕ) := movement (stays h n) (h n).1 (h n).2
  apply Tail.tendsto_of_unbounded_tail_sums (s := fun _ => 1)
    (f := fun n => plan (path β n) (β n)) (fun _ => zero_le_one)
    (fun n => (stays h n).2) step
  · intro n
    rw [path,min_eq_left (by linarith [(stays h n).1,(step n).2] :
      plan (path β n) (β n) ≤ path β n+1)]
  · intro k bound
    obtain ⟨n,hn⟩ := exists_nat_gt bound
    refine ⟨k+n,Nat.le_add_right _ _,?_⟩
    simpa using hn

theorem market_limits {β : ℕ → ℝ} (h : ∀ n, 0 ≤ β n ∧ β n ≤ 1/3) :
    (∀ n, Social.Admitted (book (path β n))) ∧
    Tendsto (fun n => r (path β n)) atTop (𝓝 (3/4)) ∧
    Tendsto (fun n => s (path β n)) atTop (𝓝 (3/4)) ∧
    Tendsto (fun n => P (path β n)) atTop (𝓝 (7/8)) ∧
    Tendsto (fun n => R (path β n)) atTop (𝓝 (7/12)) := by
  have ht := share_limit h
  have dx : Tendsto (fun n => X (path β n)) atTop (𝓝 (X (1/2))) :=
    (tendsto_const_nhds.add (ht.div_const _)).add (ht.div_const _)
  have dy : Tendsto (fun n => 1-path β n) atTop (𝓝 (1-1/2)) :=
    tendsto_const_nhds.sub ht
  have ey : Tendsto (fun n => Y (path β n)) atTop (𝓝 (Y (1/2))) :=
    (tendsto_const_nhds.add (dy.div_const _)).add tendsto_const_nhds
  refine ⟨fun n => (funded (stays h n)).2.2.2,?_,?_,?_,?_⟩
  · convert (dx.sub ht).div ht (by norm_num) using 2
    norm_num [X,wa,oa]
  · convert (ey.sub dy).div dy (by norm_num) using 2
    norm_num [Y,wb,ob]
  · convert dx.div (ht.const_mul 2) (by norm_num) using 2
    norm_num [X,wa,oa]
  · convert ey.div (dy.const_mul 3) (by norm_num) using 2
    norm_num [Y,wb,ob]

end Praxis.Receipts
