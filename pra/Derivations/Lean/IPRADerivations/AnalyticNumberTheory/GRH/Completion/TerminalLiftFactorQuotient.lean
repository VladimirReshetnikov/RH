import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftFactorMatrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPointQuotient

/-! # Computing the quotient at the three selected primes

The input consists of the certified level parameters and a table of
frames. Both norm generators, their complements, and all row conditions
are computed. The output compares classes by local divisibility of the
whole matrix difference at the first two primes and its last block of
rows at the third prime. The quotients are locally integral matrices
over the represented algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 70000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (atLevel trace_basis_at_level)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalDoubleCoset (threeMarks payload)
open RationalNormRows (levelData orderClass order_class factor_level)
open RationalStarAlgebraTraceForm (basisTraceGram)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalGainArchCofinal (level)
open TerminalNullChoice.Stage (liftRank)
open TerminalRateSelected (certified)

variable (s : Inputs) (X t : PTm 1)

def selectedRows (J U : PTm 1) :=
  levelData (firstLevelPrime s X t) (secondLevelPrime s X t) (level s X t J)
    U (two*fullCount (num 18480) X) (principalFactor s X t).bar (extraFactor s X t J).bar

def selectedRelation (L : PTm 2) (J U D x i j : PTm 1) :=
  let T := atLevel s.twist X
  let h := two*fullCount (num 18480) X
  let z := payload U h D x
  orderClass L T.E T.a (basisTraceGram T.E T.C h) U h D
    (firstLevelPrime s X t) (secondLevelPrime s X t) (level s X t J)
    (principalFactor s X t).action (extraFactor s X t J).action (pairT i z) (pairT j z)

def selectedQuotient (Y L mask : PTm 2) (J N U D x i j r : PTm 1) :=
  quotientFor (.rows threeMarks) Y L mask N s.twist X U D (modulus s X t J)
    (selectedRows s X t J U) x i j r (selectedRelation s X t L J U D x i j)

theorem selected_quotient_closed (Y L mask : PTm 2) (w J N U D x i j r : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (s.leftModulus ≐ num 18480 ⟶ rem s.twist (num 18480) ≐ num 9239 ⟶
        source s.leftModulus s.twist ⟶ source s.rightModulus s.twist ⟶
        le (cutoffWithPrincipal s t) X ⟶ certified s X t w J ⟶
        le one U ⟶ le U (two*liftRank X (nearRank X)) ⟶
        selectedQuotient s X t Y L mask J N U D x i j r) := by
  refine closeUniv 1 ?_
  ipra_enter [orig,res,srcF,srcG,large,cert,hu,rank]
  have l := principal_classes s X t Y L mask w J N U D x i orig res srcF srcG large cert rank
  have r' := principal_classes s X t Y L mask w J N U D x j orig res srcF srcG large cert rank
  have m := selected_matrices s X t w J orig res cert
  unfold selectedMatrices at m
  ipra_rcases m as ⟨hp,hq,hlt,hn,ab,cd,mb,gb⟩
  have hk := (modulus_bits s X t w J srcF srcG large cert).andE₁
  unfold selectedQuotient
  refine quotient_for r ?_ res ?_ l r'
  · have alg := (trace_basis_at_level s.twist X res).andE₂.andE₁.andE₁
    ipra_enter [pi,pj] with [alg,hu,hp,hq,hn,ab,cd,mb,gb,hlt]
    exact order_class alg hu hp hq hn ab cd mb.andE₂.andE₁ gb.andE₂.andE₁ pi pj hlt
  · exact .andI hk (factor_level hu ab cd)

#print axioms selected_quotient_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
