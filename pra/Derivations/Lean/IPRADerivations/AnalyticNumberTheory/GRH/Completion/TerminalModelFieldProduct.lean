import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEulerQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossLower

/-! Detect a nonzero reduced product at one approximate root. The discarded quotient determines the precision required of the root. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open GaussianRationalHorner (evaluate qmul_canonical)
open GaussianRationalLowerBounds (lower product_lower)
open GaussianRationalLowerOrder (lower_upper_order)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalMonicSplitProduct (productRemainder)
open TerminalCrossScalar (rows shaped)
open TerminalEulerQuotient (original productQuotient quotient)
open TerminalLatticeSample (evaluation_zero)
open TerminalQuotientKernel (zeroAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (P G H m R : PTm n) :=
  let Q := productQuotient (rows P m) G H m
  GaussianRationalVariableHornerBudget.size Q R (length Q)

theorem detect (P G H m R z S T D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S) (ht : Γ ⊢[PRAAx] le one T)
    (hd : Γ ⊢[PRAAx] lt (cost P G H m R * (S*T)) D)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (hf : Γ ⊢[PRAAx] bounded (evaluate (original P m) z) one D)
    (hg : Γ ⊢[PRAAx] lower (evaluate (scalarRows G m) z) one S)
    (hh : Γ ⊢[PRAAx] lower (evaluate (scalarRows H m) z) one T) :
    Γ ⊢[PRAAx] neg (zeroAt (productRemainder (rows P m) G H m) m) := by
  let F := rows P m
  let Q := productQuotient F G H m
  have d := le_trans (Common.one_le_succ _) hd
  have up := bounded_product_one_right d hf (TerminalCrossRemainder.horner Q R z hz)
  have low := product_lower _ _ _ _ _ _ hs ht hg hh
  have e := quotient F G H m z hm (sequence_length _ _ _) (shaped P m)
  refine .impI ?_
  have eq := e.wk.eqTrans ((qadd_congr (.eqRefl _) (evaluation_zero _ _ z Prf.hyp0)).eqTrans
    (qadd_zero_right _ (qmul_canonical _ _)))
  have b := bound_congr eq.eqSymm (one_mul _) (.eqRefl _) up.wk
  have bad := lower_upper_order _ _ _ _ _ (Common.one_le_mul _ _ hs ht).wk d.wk low.wk b
  exact le_lt_absurd _ (le_congr (by ipra_ring) (.eqRefl _) bad) hd.wk

#print axioms detect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
