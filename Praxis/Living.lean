import Praxis.Basic

noncomputable section
namespace Praxis.Living
open Finset

/- A historical employment relation, not a definition of a human being.
   Cash payment may occur after delivery. A contract records no new labour. -/
structure Hiring (Person : Type*) where
  bearer : Person
  buyer : Person
  distinct : bearer ≠ buyer
  start : ℕ
  stop : ℕ
  term : start < stop
  wage : ℝ
  positive : 0 < wage

def Right {P : Type*} (h : Hiring P) (n : ℕ) := h.start ≤ n ∧ n < h.stop

theorem temporary {P : Type*} (h : Hiring P) :
    Right h h.start ∧ ∀ n, h.stop ≤ n → ¬ Right h n :=
  ⟨⟨le_rfl,h.term⟩,fun _ hn hr => not_lt.mpr hn hr.2⟩

-- New labour is an independent observation, expressed in units of social simple
-- labour. `need` measures normal reproduction, not the money actually paid.
structure Shift where
  time : ℝ
  effective : ℝ
  need : ℝ
  lawful : 0 ≤ time
  conversion : 0 ≤ effective
  necessary : 0 < need

def fresh (d : Shift) := d.time * d.effective
def surplus (d : Shift) := fresh d - d.need  -- Signed balance, not a positive work event.
def excess {P : Type*} (h : Hiring P) (d : Shift) (money : ℝ) :=
  money * fresh d - h.wage

theorem paid_gap {P : Type*} (h : Hiring P) (d : Shift) (money : ℝ) :
    excess h d money = money * surplus d + (money*d.need-h.wage) := by
  unfold excess surplus
  ring

theorem equal_exchange {P : Type*} {h : Hiring P} {d : Shift} {money : ℝ}
    (hl : 0 < money) (he : h.wage = money * d.need) :
    0 < excess h d money ↔ d.need < fresh d := by
  rw [excess,he,sub_pos,mul_lt_mul_iff_right₀ hl]

theorem no_use {P : Type*} (h : Hiring P) (d : Shift) (money : ℝ) (hz : d.time = 0) :
    fresh d = 0 ∧ excess h d money = -h.wage := by
  simp [excess,fresh,hz]

theorem contract_cannot_determine_value {P : Type*} (h : Hiring P) (hl : 0 < h.wage) :
    ∃ a b : Shift, a.need = h.wage ∧ b.need = h.wage ∧
      excess h a 1 = 0 ∧ 0 < excess h b 1 := by
  refine ⟨⟨h.wage,1,h.wage,hl.le,zero_le_one,hl⟩,
    ⟨2*h.wage,1,h.wage,by positivity,zero_le_one,hl⟩,rfl,rfl,?_,?_⟩
  · simp [excess,fresh]
  · simp [excess,fresh]; linarith

theorem longer_use {a b : Shift} (hn : a.need = b.need)
    (he : a.effective = b.effective) (hp : 0 < a.effective) :
    surplus a < surplus b ↔ a.time < b.time := by
  unfold surplus fresh
  rw [hn,← he,sub_lt_sub_iff_right,mul_lt_mul_iff_left₀ hp]

theorem relative {a b : Shift} (hf : fresh a = fresh b) :
    surplus a < surplus b ↔ b.need < a.need := by
  unfold surplus
  rw [hf]; exact sub_lt_sub_iff_left _

theorem intensity_and_duration (a b : Shift) :
    surplus b - surplus a = (b.time-a.time)*a.effective +
      b.time*(b.effective-a.effective) + (a.need-b.need) := by
  unfold surplus fresh; ring

-- A reduction in private hours per piece and a new social norm have
-- distinguishable consequences. `past` is a historical sunk amount.
theorem norm_change {u old now past hours : ℝ} (hu : 0 < u) (hc : now < old) :
    u*now + hours < u*old + hours ∧
    (u*now+hours)-(u*past+hours) = u*(now-past) := by
  exact ⟨add_lt_add_right (mul_lt_mul_of_pos_left hc hu) _,by ring⟩

theorem productivity {hours q q' : ℝ} (hh : 0 < hours) (hq : 0 < q) (hi : q < q') :
    hours/q' < hours/q ∧ (hours/q')*q' = (hours/q)*q := by
  have hp := hq.trans hi
  exact ⟨div_lt_div_of_pos_left hh hq hi,by rw [div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hq.ne']⟩

-- Distinct questions: can this person work again? Must the means of production
-- be obtained from someone else? Does a fresh employment relation actually occur?
structure Situation where
  able : Prop
  free : Prop
  independentAccess : Prop
  hiring : Prop
  agreement : Prop

def dependent (s : Situation) := s.able ∧ s.free ∧ ¬ s.independentAccess
def renewed (s : Situation) := dependent s ∧ s.hiring ∧ s.agreement

theorem separation :
    (∃ s, s.able ∧ s.free ∧ ¬ dependent s) ∧
    (∃ s, dependent s ∧ ¬ renewed s) ∧
    (∃ s, renewed s) := by
  refine ⟨⟨⟨True,True,True,True,True⟩,?_⟩,⟨⟨True,True,False,False,False⟩,?_⟩,
    ⟨⟨True,True,False,True,True⟩,?_⟩⟩ <;> simp [dependent,renewed]

-- A conditional money-time test for a worker already dependent on wages.
-- Other access and provisioning remain independent historical facts.
def Fits (h b r spend pay other funds : ℝ) :=
  h + b + r ≤ 24 ∧ spend ≤ funds + pay + other

theorem viable_surplus_iff {b r n spend pay other funds ceiling : ℝ} :
    (∃ h, n < h ∧ h ≤ ceiling ∧ Fits h b r spend pay other funds) ↔
      n < min ceiling (24-b-r) ∧ spend ≤ funds + pay + other := by
  constructor
  · rintro ⟨h,hn,hc,ht,hp⟩
    exact ⟨lt_min (hn.trans_le hc) (by linarith),hp⟩
  · rintro ⟨hn,hp⟩
    exact ⟨_,hn,min_le_left _ _,by linarith [min_le_right ceiling (24-b-r)],hp⟩

-- If the finite deadline leaves no room beyond the necessary working time,
-- changing the nominal wage alone cannot produce this room.
theorem no_nominal_rescue {b r n : ℝ} (hd : 24 ≤ n+b+r)
    (spend pay other funds ceiling : ℝ) :
    ¬ ∃ h, n < h ∧ h ≤ ceiling ∧ Fits h b r spend pay other funds := by
  rintro ⟨h,hn,_,ht,_⟩
  linarith

end Praxis.Living
