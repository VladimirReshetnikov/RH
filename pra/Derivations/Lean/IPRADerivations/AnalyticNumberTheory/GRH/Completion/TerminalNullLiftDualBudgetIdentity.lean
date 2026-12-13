import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetAxis

/-! Apply a scalar to the exact multinomial transpose before cancelling the row multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (records sites targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open HeckeColengthResidueSums (scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianRationalHorner (qmul)
open SourceEvaluation (determinantSum fillings extent)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (coefficient)
open GaussianRationalHorner (qzero)
open ReplayLinear (network gridWidth localAgreement dualTest)
open RationalDeterminantPrimeIntegral (integral)
open LiftDual (dualMatrix flipMatrix subst_flipMatrix adjoint_flip pairing)
open ReplayLinear (commonOrder axis duality dualColumn multiplicity twist substitution)
open MinorSubst (degreeWord subst_degreeWord)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open VectorJet (rowVector)

variable {Γ : List (Fm PTm 1)}

theorem paid_identity (p F S P R d U N i J c : PTm 1) (G : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hk : Γ ⊢[PRAAx] le (commonOrder p d J (jetFunctional d U G)) (succ P))
    (word : Γ ⊢[PRAAx] degreeWord d N i d)
    (z : let T := jetFunctional d U G
         let K := commonOrder p d J T
         let C := LiftSubst.matrix p F S P (flipMatrix R N U) d N U
         Γ ⊢[PRAAx] scalarVector (pw p K) F c (dualColumn p K F d U i J T C) ≐ sequence zero F zero) :
    let T := jetFunctional d U G
    let K := commonOrder p d J T
    let B := LiftSubst.matrix p F S P R d U N
    Γ ⊢[PRAAx] scalarVector (pw p K) F c
      (scalarVector (pw p K) F (multiplicity d N i) (rowVector p K F T B J i)) ≐ sequence zero F zero := by
  intro T K B
  have e := flip_identity p F S P R d U N i K J T hp hF hk word
  refine Prf.eqTrans ?_ z
  ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl (pw p K),.eqRefl F,.eqRefl c,e.eqSymm] using [HeckeColengthResidueSums.subst_scalarVector]

#print axioms paid_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
