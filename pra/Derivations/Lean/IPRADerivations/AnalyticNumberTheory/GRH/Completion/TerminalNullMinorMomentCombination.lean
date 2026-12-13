import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentOutput

/-! Multiplication by the fixed twist commutes with a natural
combination of the selected basis vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weighted_coordinate_single
  coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def combination (p F S H A d X N l : PTm n) :=
  ap2 (sumF (coordinateBody amount twisted)) N (pairT (outputData p F S H A d X) l)
ipra_subst combination

theorem combination_at (p F S H A d X i l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody amount twisted) i (pairT (outputData p F S H A d X) l) ≐
      entry X i * entry (liftMul p F S H A (coordinateVector F (d*i))) l := by
  refine (coordinate_body_at _ _ _ _ _).eqTrans ?_
  refine congrMul ((amount_at _ _ _ _ _ _ _ _).eqTrans (scale_at _ _ _ _)) (entry_congr ?_ (.eqRefl _))
  exact (twisted_at _ _ _ _ _ _ _ _).eqTrans
    (HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl _) (unit_at _ _ _ _))

theorem combine (p F S H A d X N l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (liftMul p F S H A (input (pw p (succ H)) F d X N)) l ≐
      rem (combination p F S H A d X N l) (pw p (succ H)) := by
  have h : Γ ⊢[PRAAx] liftMul p F S H A (input (pw p (succ H)) F d X N) ≐
      weightedVector amount twisted (pw p (succ H)) F N (outputData p F S H A d X) := by
    refine lift_weighted scaleBody unitBody amount twisted p F S H A N
      (source F d X) (outputData p F S H A d X) hp hF ?_
    ipra_enter [_hi] using [subst_source,subst_outputData]
    exact .andI (amount_at _ _ _ _ _ _ _ _).eqSymm (twisted_at _ _ _ _ _ _ _ _).eqSymm
  exact (entry_congr h (.eqRefl _)).eqTrans (weighted_vector_at _ _ _ _ _ _ _ hl)

#print axioms combination_at
#print axioms combine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
