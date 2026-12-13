import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayScalePower

/-! Scalar multiplication distributes over reduced vector sums, including the initial zero vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open ReplaySource (scale_mul scale_entry scale_unit from_scalar to_scalar lifted_to_scalar)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalJetResidueProducts (zero_coordinates_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_lift_zero (p F H c : PTm n) :
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F c (liftZero p F H) (liftZero p F H) := by
  unfold scaledCoordinates
  ipra_enter [hl] using [subst_entry,subst_liftZero]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates (pw (Syn.shift p) (succ (Syn.shift H))) _) hl
  exact z.eqTrans ((congrAp2 remF ((congrMul (.eqRefl _) z).eqTrans (mul_zero _))
    (.eqRefl _)).eqTrans (rem_zero _)).eqSymm

theorem scale_sum (q F c X U Y V : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hx : Γ ⊢[PRAAx] scaledCoordinates q F c X U)
    (hy : Γ ⊢[PRAAx] scaledCoordinates q F c Y V) :
    Γ ⊢[PRAAx] scaledCoordinates q F c (sumVector q F X Y) (sumVector q F U V) := by
  unfold scaledCoordinates
  ipra_enter [hl] with [hq,hx,hy] using [subst_sumVector,subst_scaledCoordinates,subst_entry]
  have pos := Common.pos_of_one_le hq
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans ?_
  refine (rem_add_congr pos (rem_eq_of_eq_rem pos (scale_entry _ _ _ _ _ _ hx hl))
    (rem_eq_of_eq_rem pos (scale_entry _ _ _ _ _ _ hy hl))).eqTrans ?_
  refine Prf.eqTrans ?_ (rem_mul_congr pos (.eqRefl _)
    (rem_eq_of_eq_rem pos (sum_vector_at _ _ _ _ _ hl))).eqSymm
  exact congrAp2 remF (mul_add _ _ _).eqSymm (.eqRefl _)

#print axioms scale_lift_zero
#print axioms scale_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
