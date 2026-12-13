import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullEdgeTotals
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairing

/-! Sum the actual row prices from every column of a fixed height. Each
column may use its own pairing matrix. Only the incident prices are
shared by the columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.SumTactics (sum_const_of)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def framePrice (p D S Y h L B : PTm n) :=
  weight (commonCosts p D S (formTable (packet p D S) Y h L) h L B) h

ipra_subst framePrice [subst_weight,subst_commonCosts,subst_formTable,subst_packet]

theorem frame_price (p D S Y h L B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] framePrice p D S Y h L B ≐ blockWeight h B L :=
  (common_frame p D S (formTable (packet p D S) Y h L) h L B hp hD hh).andE₂

def columnData (p D S F h L B : PTm n) :=
  pairT (pairT p D) (pairT (pairT S F) (pairT h (pairT L B)))

ipra_subst columnData

def columnPriceBody : PTm 2 :=
  let z := var 1
  let a := fstT z
  let b := fstT (sndT z)
  let c := sndT (sndT z)
  framePrice (fstT a) (sndT a) (fstT b) (entry (sndT b) (var 0)) (fstT c)
    (fstT (sndT c)) (sndT (sndT c))

def columnSum (p D S F h L B κ : PTm n) :=
  ap2 (sumF columnPriceBody) κ (columnData p D S F h L B)

ipra_subst columnSum [subst_columnData]

theorem column_price_at (p D S F h L B j : PTm n) :
    Γ ⊢[PRAAx] inst2 columnPriceBody j (columnData p D S F h L B) ≐
      framePrice p D S (entry F j) h L B := by
  ipra_eval [columnPriceBody,subst_framePrice,columnData]

theorem column_sum (p D S F h L B κ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] columnSum p D S F h L B κ ≐ blockWeight h B L * κ := by
  refine .eqTrans ?_ (mul_comm κ _)
  apply sum_const_of
  ipra_enter [_hi] with [hp,hD,hh] using [Fermat.subst_prime,subst_columnData,subst_blockWeight]
  ipra_rw [column_price_at]
  exact frame_price _ _ _ _ _ _ _ hp hD hh

theorem column_sum_zero (p D S F L B κ : PTm n) :
    Γ ⊢[PRAAx] columnSum p D S F zero L B κ ≐ zero := by
  unfold columnSum
  ipra_sum_zero [_hi] using [subst_columnData]
  ipra_rw [column_price_at]
  exact sum_zero _ _

theorem column_sum_le (p D S F h L B κ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (columnSum p D S F h L B κ) (blockWeight h B L * κ) := by
  ipra_cases (zero_or_succ h) as [empty,full] with [hp,hD]
  · ipra_rw [empty,column_sum_zero] using [subst_columnSum,subst_blockWeight]
    exact zero_le _
  exact le_congr (column_sum p D S F h L B κ hp hD (Order.zero_lt_of_eq_succ full)).eqSymm
    (.eqRefl _) (le_refl _)

#print axioms frame_price
#print axioms column_price_at
#print axioms column_sum
#print axioms column_sum_zero
#print axioms column_sum_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
