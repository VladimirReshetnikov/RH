import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeRates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullStageHeightSplit
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.WeightedSelector

/-! # A signed lower bound for the selector of one lift

Use the original prime numerator for one lift. The height of
the columns determines the required degree, independently of
which singletons were marked. The exponent depth no longer
appears as a power in the denominator of the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GradedExponential
  (selectorCeiling netAllowance subst_netAllowance weighted_selector)
open LeanProofs.IPRA.Foundations.SignedFloor (zceil)
open LeanProofs.IPRA.Algebra.FiniteSeries (gapPowerSum)
open ReducedResidues (forwardTable inverseTable subst_forwardTable subst_inverseTable)
open TerminalNullChoice (gainInputs columnGain)
open TerminalNullChoice.Stage (table level baseShift columnOffset boxOffset subst_table
  subst_level subst_columnOffset subst_boxOffset)
open TerminalOriginalPrimeGainSum (gainNumerator subst_data)
open ExponentialScales (scales)
open Primes (prime)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def stageDegree (D q places x N b m h j g : PTm k) :=
  boxTotal (residueOrders D q x b) (residueWeights D places x N b) m (boxOffset m h j g) (phi D)

def stageCounts (D q places x N b m h j g : PTm k) :=
  table (residueOrders D q x b) (residueWeights D places x N b) m h j g (phi D)

def stageFees (p J M K D n E r : PTm k) :=
  directedFees p J M K (forwardTable p D E r) (inverseTable p D E r) E n r (phi D)

ipra_subst [stageDegree,stageCounts,stageFees] [subst_boxTotal,subst_residueOrders,subst_residueWeights,
  subst_table,subst_boxOffset,subst_directedFees,subst_forwardTable,subst_inverseTable,phi]

/-- E consists of the positive exponents only. Z pays for any
additional column at exponent zero. -/
def stageAllowance (d p q D places x N b m h j g M E r den I C Z : PTm k) :=
  let Q := phi D
  let W := residueWeights D places x N b
  let B := columnOffset m h j g
  let y := creditParams d p N M (residueOrders D q x b) W m B (boxOffset m h j g)
    (forwardTable p D E r) E
  netAllowance den I C (two*fact N) (gainNumerator d p q D places x N b one m)
    (totalCredit false Q r y) (totalCredit true Q r y) (columnTotal W B Q) Z

ipra_subst stageAllowance [subst_netAllowance,subst_creditParams,subst_totalCredit,subst_columnTotal,
  subst_residueWeights,subst_residueOrders,subst_forwardTable,subst_columnOffset,subst_boxOffset,
  gainNumerator,subst_data,phi,fact,subst_ap2]

theorem stage_selector (d p J q D places x N b m h j g M E r den I C Z degree cost w fees : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (sc : Γ ⊢[PRAAx] scales p den I C) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (hm : Γ ⊢[PRAAx] lt one m)
    (hh : Γ ⊢[PRAAx] le one h) (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (limited : Γ ⊢[PRAAx] boundedEdges E J r) (rates : Γ ⊢[PRAAx] uniformRates d p E r den I)
    (gain : Γ ⊢[PRAAx] gainNumerator d p q D places x N b one m ≐
      one*columnGain D E r (gainInputs d p q D places x N b m))
    (geom : Γ ⊢[PRAAx] le (I*gapPowerSum p J E r) (monus C one*pw p J))
    (mass : Γ ⊢[PRAAx] le (stageDegree D q places x N b m h j g) degree)
    (bill : Γ ⊢[PRAAx] le fees
      (pw p J*Z+stageFees p J M (stageCounts D q places x N b m h j g) D (level m h j) E r)) :
    Γ ⊢[PRAAx] zle
      (zceil (stageAllowance d p q D places x N b m h j g M E r den I C Z) (two*fact N*den) -
        ZT.ofNat (w+cost))
      (selectorCeiling p J den I C degree cost w fees) := by
  have balance := positive_fee_bound d p J q D places x N b m h j g M E r den I
    (le_trans Common.one_le_two hp.andE₁) hD hx hN hb div cop hm hh room limited rates
  have normalize : Γ ⊢[PRAAx] two*I*fact N ≐ two*fact N*I := by ipra_ring
  have replaceGain := (gain.eqTrans (one_mul _)).eqSymm
  ipra_rw [replaceGain,normalize] at balance
  have pos := Common.one_le_mul _ _ (Common.one_le_two (Γ := Γ)) (Common.one_le_of_pos (Primes.fact_pos N))
  have split := stage_height_split (Γ := Γ) (residueOrders D q x b) (residueWeights D places x N b)
    m (columnOffset m h j g) (boxOffset m h j g) (phi D)
  exact weighted_selector hp sc pos balance geom
    (le_congr split.eqSymm (.eqRefl _) (add_le_add_right _ mass)) bill

#print axioms stage_selector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
