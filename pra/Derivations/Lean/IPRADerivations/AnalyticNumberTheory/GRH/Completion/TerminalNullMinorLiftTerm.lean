import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftRowFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftPartial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesProduct

/-! The transformed row agrees with the corresponding term of
the coordinate projection. Only the integral side of the congruence
needs an integrality proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFubini (rowSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem agrees_term (p F S H Q A l J c D B v w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hB : Γ ⊢[PRAAx] le one B) :
    let U := bound D B F Q
    let d := fixedData p F S H Q A l J c U
    let T := table p F H J c D B v Q
    Γ ⊢[PRAAx] qAgrees p (succ H)
      (inst2 (embedBody (natCode projectedTerm)) w (pairT (projectData p F S H Q A T) l))
      (inst2 (rowSumBody square) w (pairT (pw (succ U) Q) (fullData d D B v (succ U) Q))) := by
  intro U d T
  rw [visible_body_at]
  refine q_agree_congr ((visible_congr (projected_term_at _ _ _ _ _ _ _ _ _)).eqTrans
    ((visible_mul _ _).eqTrans (qmul_commutative _ _))).eqSymm
    (row_at p F S H Q A l J c U D B v w).eqSymm ?_
  exact q_agree_mul hp (visible_integral _ _ hp) (visible_integral _ _ hp)
    (q_agree_self _ _ hp) (weight_tuple p F H J c D B v Q w hp hF hB)

#print axioms agrees_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
