import Praxis.Basic

/-!
## What can be recovered from an observation?

`factorsThrough_iff` asks whether the target is constant on each fibre of the
observation map. The examples specify both the map and the possible histories.
In the service example the common observation is imposed by definition and the
two exploitation judgments are hypotheses.

These results concern information loss. They do not explain how wage labour
arises, why surplus value appears as profit on total capital, or why that form
can govern decisions even when the entire production history is known.
-/

namespace Praxis.Appearance

noncomputable section

theorem factorsThrough_iff {X Y Z : Type*} [Nonempty Z] (f : X → Y) (g : X → Z) :
    (∃ k : Y → Z, ∀ x, k (f x) = g x) ↔
      ∀ a b, f a = f b → g a = g b := by
  constructor
  · rintro ⟨k, hk⟩ a b hab
    exact (hk a).symm.trans ((congrArg k hab).trans (hk b))
  · intro hg
    classical
    let k : Y → Z := fun y =>
      if h : ∃ x, f x = y then g (Classical.choose h)
      else Classical.choice ‹Nonempty Z›
    refine ⟨k, fun x => ?_⟩
    have hx : ∃ a, f a = f x := ⟨x, rfl⟩
    dsimp only [k]
    rw [dif_pos hx]
    exact hg _ x (Classical.choose_spec hx)

end

inductive SectorState where
  | firstLower
  | secondLower

structure MonetaryLedger where
  totalCost : ℤ × ℤ
  wages : ℤ × ℤ
  sales : ℤ × ℤ

structure LabourObservation where
  necessaryLabour : ℤ × ℤ
  sociallyValidLivingLabour : ℤ × ℤ

/-- Total monetary costs already include monetary wages. -/
def monetaryLedger (_ : SectorState) : MonetaryLedger :=
  ⟨(8, 8), (4, 4), (12, 12)⟩

def consumedConstantCapitalValue : ℤ × ℤ := (4, 4)

def labourObservation : SectorState → LabourObservation
  | .firstLower => ⟨(4, 4), (6, 10)⟩
  | .secondLower => ⟨(4, 4), (10, 6)⟩

def productValue (state : SectorState) : ℤ × ℤ :=
  let newLabour := (labourObservation state).sociallyValidLivingLabour
  (consumedConstantCapitalValue.1 + newLabour.1,
    consumedConstantCapitalValue.2 + newLabour.2)

def surplusFromLabour (labour : LabourObservation) : ℤ × ℤ :=
  (labour.sociallyValidLivingLabour.1 - labour.necessaryLabour.1,
    labour.sociallyValidLivingLabour.2 - labour.necessaryLabour.2)

def surplusLabour (state : SectorState) : ℤ × ℤ :=
  surplusFromLabour (labourObservation state)

def sectorOrder (amounts : ℤ × ℤ) : Ordering :=
  compare amounts.1 amounts.2

def surplusOrdering (state : SectorState) : Ordering :=
  sectorOrder (surplusLabour state)

theorem sectorValuesAndSurplus :
    productValue .firstLower = (10, 14) ∧ productValue .secondLower = (14, 10) ∧
      surplusLabour .firstLower = (2, 6) ∧ surplusLabour .secondLower = (6, 2) := by
  decide

theorem aggregateEqualities (state : SectorState) :
    let ledger := monetaryLedger state
    let values := productValue state
    let surplus := surplusLabour state
    ledger.sales.1 + ledger.sales.2 = values.1 + values.2 ∧
      (ledger.sales.1 - ledger.totalCost.1) + (ledger.sales.2 - ledger.totalCost.2) =
        surplus.1 + surplus.2 := by
  cases state <;> decide

theorem noSurplusRecoveryFromLedger :
    ¬ ∃ k : MonetaryLedger → ℤ × ℤ, ∀ state, k (monetaryLedger state) = surplusLabour state := by
  intro recover
  have sameSurplus := (factorsThrough_iff monetaryLedger surplusLabour).mp recover
    .firstLower .secondLower rfl
  exact (by decide : surplusLabour .firstLower ≠ surplusLabour .secondLower) sameSurplus

theorem noSurplusOrderingRecoveryFromLedger :
    ¬ ∃ k : MonetaryLedger → Ordering,
      ∀ state, k (monetaryLedger state) = surplusOrdering state := by
  intro recover
  have sameOrder := (factorsThrough_iff monetaryLedger surplusOrdering).mp recover
    .firstLower .secondLower rfl
  exact (by decide : surplusOrdering .firstLower ≠ surplusOrdering .secondLower) sameOrder

theorem surplusAndOrderingRecoveryWithLabour :
    ∃ amounts : MonetaryLedger × LabourObservation → ℤ × ℤ,
      ∃ ordering : MonetaryLedger × LabourObservation → Ordering,
        ∀ state,
          amounts (monetaryLedger state, labourObservation state) = surplusLabour state ∧
          ordering (monetaryLedger state, labourObservation state) = surplusOrdering state := by
  exact ⟨fun observation => surplusFromLabour observation.2,
    fun observation => sectorOrder (surplusFromLabour observation.2),
    fun _ => ⟨rfl, rfl⟩⟩

inductive ServiceRelation where
  | directPaymentForPersonalConsumption
  | capitalEmploymentForSale

/-- `Unit` represents the one common use value; both services take one hour. -/
def serviceObservation (_ : ServiceRelation) : Unit × ℕ := ((), 1)

theorem noServiceRelationRecovery :
    ¬ ∃ k : Unit × ℕ → ServiceRelation,
      ∀ relation, k (serviceObservation relation) = relation := by
  letI : Nonempty ServiceRelation := ⟨.directPaymentForPersonalConsumption⟩
  intro recover
  have sameRelation := (factorsThrough_iff serviceObservation id).mp recover
    .directPaymentForPersonalConsumption .capitalEmploymentForSale rfl
  cases sameRelation

/-- The two exploitation judgments are premises, independent of the common observation. -/
theorem noExploitationRecoveryFromServiceObservation (exploitation : ServiceRelation → Prop)
    (personal : ¬ exploitation .directPaymentForPersonalConsumption)
    (capital : exploitation .capitalEmploymentForSale) :
    ¬ ∃ k : Unit × ℕ → Prop, ∀ relation, k (serviceObservation relation) = exploitation relation := by
  intro recover
  have sameJudgment := (factorsThrough_iff serviceObservation exploitation).mp recover
    .directPaymentForPersonalConsumption .capitalEmploymentForSale rfl
  exact personal (sameJudgment.mpr capital)

end Praxis.Appearance
