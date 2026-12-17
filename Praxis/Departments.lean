import Praxis.Basic

namespace Praxis.Departments

noncomputable section

/-- All entries are values. `v` and `deltaV` are amounts of money wages, and `b`
is the value set aside for the capitalists' personal consumption. -/
structure Department where
  c : ℝ
  v : ℝ
  m : ℝ
  deltaC : ℝ
  deltaV : ℝ
  b : ℝ

def Department.output (d : Department) : ℝ :=
  d.c + d.v + d.m

def Department.SurplusAllocated (d : Department) : Prop :=
  d.m = d.deltaC + d.deltaV + d.b

def Department.meansRequirement (d : Department) : ℝ :=
  d.c + d.deltaC

/-- Money available for personal expenditure from a department. This records no
assignment of particular consumption goods to workers. -/
def Department.personalBudget (d : Department) : ℝ :=
  d.v + d.deltaV + d.b

/-- I supplies means of production and II supplies articles of personal
consumption. In the closed two-department scheme with all funds spent and
full exchange at value, compensation requires both social totals to clear. -/
def TotalCompensation (I II : Department) : Prop :=
  I.output = I.meansRequirement + II.meansRequirement ∧
  II.output = I.personalBudget + II.personalBudget

theorem output_eq_means_add_personalBudget (d : Department)
    (h : d.SurplusAllocated) :
    d.output = d.meansRequirement + d.personalBudget := by
  unfold Department.SurplusAllocated at h
  unfold Department.output Department.meansRequirement Department.personalBudget
  linarith

theorem social_value_budget (I II : Department)
    (hI : I.SurplusAllocated) (hII : II.SurplusAllocated) :
    I.output + II.output =
      (I.meansRequirement + II.meansRequirement) + (I.personalBudget + II.personalBudget) := by
  linarith [output_eq_means_add_personalBudget I hI, output_eq_means_add_personalBudget II hII]

theorem total_compensation_iff_cross_department (I II : Department)
    (hI : I.SurplusAllocated) (hII : II.SurplusAllocated) :
    TotalCompensation I II ↔ I.v + I.deltaV + I.b = II.c + II.deltaC := by
  have hi := output_eq_means_add_personalBudget I hI
  have hii := output_eq_means_add_personalBudget II hII
  unfold TotalCompensation
  change _ ↔ I.personalBudget = II.meansRequirement
  constructor
  · rintro ⟨hMeans, _⟩
    linarith
  · intro hCross
    exact ⟨by linarith, by linarith⟩

theorem simple_reproduction_iff (I II : Department)
    (hI : I.SurplusAllocated) (hII : II.SurplusAllocated)
    (hcI : I.deltaC = 0) (hvI : I.deltaV = 0)
    (hcII : II.deltaC = 0) (_hvII : II.deltaV = 0) :
    TotalCompensation I II ↔ I.v + I.m = II.c := by
  unfold Department.SurplusAllocated at hI
  have hb : I.b = I.m := by linarith only [hI, hcI, hvI]
  rw [total_compensation_iff_cross_department I II hI hII]
  simp only [hvI, hcII, add_zero, hb]

/-- With the means of production fully paid for, the rest of the aggregate
money budget is either paid for personal consumption or retained as net
hoard `H`. The payment identity excludes any additional offsetting outlay. -/
theorem consumption_realization_gap_eq_net_hoard (I II : Department)
    (hI : I.SurplusAllocated) (hII : II.SurplusAllocated)
    (meansPaid consumptionPaid H : ℝ) (hH : 0 < H)
    (hMeansPaid : meansPaid = I.output)
    (hPayments : meansPaid + consumptionPaid + H =
      (I.meansRequirement + II.meansRequirement) + (I.personalBudget + II.personalBudget)) :
    II.output - consumptionPaid = H ∧ 0 < II.output - consumptionPaid := by
  have hGap : II.output - consumptionPaid = H := by
    linarith [social_value_budget I II hI hII]
  exact ⟨hGap, hGap.symm ▸ hH⟩

def simpleI : Department := ⟨4000, 1000, 1000, 0, 0, 1000⟩
def simpleII : Department := ⟨2000, 500, 500, 0, 0, 500⟩

theorem marx_simple_reproduction :
    simpleI.SurplusAllocated ∧ simpleII.SurplusAllocated ∧
    simpleI.output = 6000 ∧ simpleII.output = 3000 ∧
    simpleI.v + simpleI.m = 2000 ∧ TotalCompensation simpleI simpleII := by
  norm_num [simpleI, simpleII, Department.SurplusAllocated, Department.output,
    TotalCompensation, Department.meansRequirement, Department.personalBudget]

def expandedI : Department := ⟨4000, 1000, 1000, 400, 100, 500⟩
def expandedII : Department := ⟨1500, 750, 750, 100, 50, 600⟩

theorem marx_expanded_first_year :
    expandedI.SurplusAllocated ∧ expandedII.SurplusAllocated ∧
    expandedI.output = 6000 ∧ expandedII.output = 3000 ∧
    expandedI.b = 500 ∧ expandedII.b = 600 ∧
    expandedI.personalBudget = 1600 ∧ expandedII.meansRequirement = 1600 ∧
    TotalCompensation expandedI expandedII := by
  norm_num [expandedI, expandedII, Department.SurplusAllocated, Department.output,
    TotalCompensation, Department.meansRequirement, Department.personalBudget]

/-- The accumulated constant and variable capital enter the following year.
In this example the next surplus again equals the next variable capital. -/
def nextI : Department := ⟨4400, 1100, 1100, 440, 110, 550⟩
def nextII : Department := ⟨1600, 800, 800, 160, 80, 560⟩

theorem marx_expanded_next_year :
    nextI.c = expandedI.c + expandedI.deltaC ∧
    nextI.v = expandedI.v + expandedI.deltaV ∧ nextI.m = nextI.v ∧
    nextII.c = expandedII.c + expandedII.deltaC ∧
    nextII.v = expandedII.v + expandedII.deltaV ∧ nextII.m = nextII.v ∧
    nextI.SurplusAllocated ∧ nextII.SurplusAllocated ∧
    nextI.output = 6600 ∧ nextII.output = 3200 ∧
    nextI.personalBudget = 1760 ∧ nextII.meansRequirement = 1760 ∧
    TotalCompensation nextI nextII := by
  norm_num [expandedI, expandedII, nextI, nextII, Department.SurplusAllocated,
    Department.output, TotalCompensation, Department.meansRequirement, Department.personalBudget]

/-- Redirecting 100 of I's accumulation from variable to constant capital
leaves total planned expenditure unchanged. -/
def shortageI : Department := { expandedI with deltaC := 500, deltaV := 0 }

theorem social_budget_balances_with_means_shortage :
    shortageI.SurplusAllocated ∧ expandedII.SurplusAllocated ∧
    shortageI.output + expandedII.output = 9000 ∧
    (shortageI.meansRequirement + expandedII.meansRequirement) +
      (shortageI.personalBudget + expandedII.personalBudget) = 9000 ∧
    shortageI.meansRequirement + expandedII.meansRequirement = 6100 ∧
    shortageI.personalBudget + expandedII.personalBudget = 2900 ∧
    shortageI.meansRequirement + expandedII.meansRequirement - shortageI.output = 100 ∧
    ¬ TotalCompensation shortageI expandedII := by
  norm_num [shortageI, expandedI, expandedII, Department.SurplusAllocated,
    Department.output, TotalCompensation, Department.meansRequirement, Department.personalBudget]

end

end Praxis.Departments
