import Praxis.Basic

namespace Praxis.Payments

noncomputable section

abbrev Balance (Household : Type*) := Household → ℝ

structure Transfer (Household : Type*) where
  payer : Household
  payee : Household
  amount : ℝ
  nonneg : 0 ≤ amount

variable {Household : Type*}

/-- The payer must have the gross amount before the entry is posted, even for a self-transfer. -/
def CanPay (balance : Balance Household) (transfer : Transfer Household) : Prop :=
  transfer.amount ≤ balance transfer.payer

variable [DecidableEq Household]

def post (balance : Balance Household) (transfer : Transfer Household) : Balance Household :=
  fun h => balance h - (if h = transfer.payer then transfer.amount else 0) +
    (if h = transfer.payee then transfer.amount else 0)

theorem post_self (balance : Balance Household) (transfer : Transfer Household)
    (hself : transfer.payer = transfer.payee) : post balance transfer = balance := by
  funext h
  simp [post, hself]

theorem post_nonnegative (balance : Balance Household) (transfer : Transfer Household)
    (hbalance : ∀ h, 0 ≤ balance h) (hpay : CanPay balance transfer) :
    ∀ h, 0 ≤ post balance transfer h := by
  intro h
  have hdebit : (if h = transfer.payer then transfer.amount else 0) ≤ balance h := by
    split
    · rename_i heq
      simpa [heq] using hpay
    · exact hbalance h
  have hcredit : 0 ≤ (if h = transfer.payee then transfer.amount else 0) := by
    split
    · exact transfer.nonneg
    · exact le_rfl
  exact add_nonneg (sub_nonneg.mpr hdebit) hcredit

def postAll (balance : Balance Household) : List (Transfer Household) → Balance Household
  | [] => balance
  | transfer :: rest => postAll (post balance transfer) rest

def CanPostAll (balance : Balance Household) : List (Transfer Household) → Prop
  | [] => True
  | transfer :: rest => CanPay balance transfer ∧ CanPostAll (post balance transfer) rest

theorem postAll_nonnegative (balance : Balance Household) (transfers : List (Transfer Household))
    (hbalance : ∀ h, 0 ≤ balance h) (hpay : CanPostAll balance transfers) :
    ∀ h, 0 ≤ postAll balance transfers h := by
  induction transfers generalizing balance with
  | nil => exact hbalance
  | cons transfer rest ih =>
    exact ih (post balance transfer) (post_nonnegative balance transfer hbalance hpay.1) hpay.2

open scoped BigOperators

theorem post_total [Fintype Household] (balance : Balance Household)
    (transfer : Transfer Household) :
    ∑ h, post balance transfer h = ∑ h, balance h := by
  classical
  simp [post, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem postAll_total [Fintype Household] (balance : Balance Household)
    (transfers : List (Transfer Household)) :
    ∑ h, postAll balance transfers h = ∑ h, balance h := by
  induction transfers generalizing balance with
  | nil => rfl
  | cons transfer rest ih =>
    exact (ih (post balance transfer)).trans (post_total balance transfer)

structure DueFlows where
  inflow : ℕ → ℝ
  outflow : ℕ → ℝ
  inflow_nonneg : ∀ t, 0 ≤ inflow t
  outflow_nonneg : ∀ t, 0 ≤ outflow t

/-- Net outflow over the first `n` dates, numbered from zero. -/
def prefixNetOutflow (flows : DueFlows) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, (flows.outflow t - flows.inflow t)

/-- Cash just before the current date's receipts and payments. -/
def openingCash (initial : ℝ) (flows : DueFlows) : ℕ → ℝ
  | 0 => initial
  | t + 1 => openingCash initial flows t + flows.inflow t - flows.outflow t

theorem openingCash_eq (initial : ℝ) (flows : DueFlows) (n : ℕ) :
    openingCash initial flows n = initial - prefixNetOutflow flows n := by
  induction n with
  | zero => simp [openingCash, prefixNetOutflow]
  | succ n ih =>
    simp only [openingCash, ih, prefixNetOutflow, Finset.sum_range_succ]
    ring

/-- Receipts due at `t` are exogenous and available for payments due at that same date. -/
def CanSettleAt (initial : ℝ) (flows : DueFlows) (t : ℕ) : Prop :=
  flows.outflow t ≤ openingCash initial flows t + flows.inflow t

theorem canSettleAt_iff_prefix (initial : ℝ) (flows : DueFlows) (t : ℕ) :
    CanSettleAt initial flows t ↔ prefixNetOutflow flows (t + 1) ≤ initial := by
  change flows.outflow t ≤ openingCash initial flows t + flows.inflow t ↔ _
  rw [openingCash_eq]
  simp only [prefixNetOutflow, Finset.sum_range_succ]
  constructor <;> intro h <;> linarith

/-- For the first `horizon` dates; the empty prefix costs zero. -/
theorem canSettleThrough_iff_prefix (initial : ℝ) (flows : DueFlows) (horizon : ℕ)
    (hinitial : 0 ≤ initial) :
    (∀ t < horizon, CanSettleAt initial flows t) ↔
      (∀ n ≤ horizon, prefixNetOutflow flows n ≤ initial) := by
  constructor
  · intro h n hn
    cases n with
    | zero => simpa [prefixNetOutflow] using hinitial
    | succ t => exact (canSettleAt_iff_prefix initial flows t).mp (h t (by omega))
  · intro h t ht
    exact (canSettleAt_iff_prefix initial flows t).mpr (h (t + 1) (by omega))

theorem canSettleAlways_iff_prefix (initial : ℝ) (flows : DueFlows) (hinitial : 0 ≤ initial) :
    (∀ t, CanSettleAt initial flows t) ↔ ∀ n, prefixNetOutflow flows n ≤ initial := by
  constructor
  · intro h n
    exact (canSettleThrough_iff_prefix initial flows n hinitial).mp (fun t _ => h t) n le_rfl
  · intro h t
    exact (canSettleAt_iff_prefix initial flows t).mpr (h (t + 1))

def mutualDebts : List (Transfer Bool) :=
  [⟨false, true, 1, zero_le_one⟩, ⟨true, false, 1, zero_le_one⟩]

/-- The two scheduled entries have zero net effect on each account. -/
theorem mutualDebts_zeroNet : postAll (fun _ => 0) mutualDebts = (fun _ => 0) := by
  funext h
  cases h <;> norm_num [mutualDebts, postAll, post]

/-- Neither household can make a gross unit payment from zero cash. -/
theorem mutualDebts_noFirstPayment :
    ∀ transfer ∈ mutualDebts, ¬ CanPay (fun _ => 0) transfer := by
  intro transfer htransfer
  simp only [mutualDebts, List.mem_cons, List.mem_nil_iff, or_false] at htransfer
  rcases htransfer with rfl | rfl <;> norm_num [CanPay]

theorem mutualDebts_cannotPost : ¬ CanPostAll (fun _ => 0) mutualDebts := by
  norm_num [mutualDebts, CanPostAll, CanPay]

def bridgedCash : Balance Bool := fun h => if h = false then 1 else 0

/-- The first payer borrows one unit, recovers it on the second payment, and can return it. -/
theorem mutualDebts_clearedWithBridge :
    CanPostAll bridgedCash mutualDebts ∧
      postAll bridgedCash mutualDebts = bridgedCash := by
  constructor
  · norm_num [mutualDebts, CanPostAll, CanPay, post, bridgedCash]
  · funext h
    cases h <;> norm_num [mutualDebts, postAll, post, bridgedCash]

/-- The bridge supplies cash, whereas an uncollected receivable does not. -/
def CanReplenish (cash replacementCost bridge : ℝ) : Prop :=
  0 ≤ bridge ∧ replacementCost ≤ cash + bridge

theorem canReplenish_iff_positivePart_le (cash replacementCost bridge : ℝ) :
    CanReplenish cash replacementCost bridge ↔ max (replacementCost - cash) 0 ≤ bridge := by
  rw [CanReplenish, max_le_iff]
  constructor
  · rintro ⟨hzero, hcost⟩
    exact ⟨by linarith, hzero⟩
  · rintro ⟨hcost, hzero⟩
    exact ⟨hzero, by linarith⟩

theorem positivePart_isLeastBridge (cash replacementCost : ℝ) :
    IsLeast {bridge : ℝ | CanReplenish cash replacementCost bridge}
      (max (replacementCost - cash) 0) := by
  refine ⟨(canReplenish_iff_positivePart_le cash replacementCost _).mpr le_rfl, ?_⟩
  intro bridge hbridge
  exact (canReplenish_iff_positivePart_le cash replacementCost bridge).mp hbridge

/-- The sale is recognized as a receivable. The material used is booked at `bookCost`. -/
theorem creditSale_profit_without_cash (receivable bookCost cash replacementCost : ℝ)
    (hprofit : bookCost < receivable) (hshort : cash < replacementCost) :
    0 < receivable - bookCost ∧ ¬ CanReplenish cash replacementCost 0 ∧
      IsLeast {bridge : ℝ | CanReplenish cash replacementCost bridge}
        (max (replacementCost - cash) 0) := by
  refine ⟨sub_pos.mpr hprofit, ?_, positivePart_isLeastBridge cash replacementCost⟩
  intro h
  exact (not_le.mpr hshort) (by simpa using h.2)

theorem creditSale_example :
    (0 : ℝ) < 2 - 1 ∧ ¬ CanReplenish 0 1 0 ∧
      IsLeast {bridge : ℝ | CanReplenish 0 1 bridge} 1 := by
  simpa using creditSale_profit_without_cash 2 1 0 1 (by norm_num) (by norm_num)

end

end Praxis.Payments
