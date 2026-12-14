import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftedFrequency
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaContributionResidue

/-! Take a normalized coordinate of a prefactor monomial times one weighted occurrence list. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open private scale_by_zero from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyVector
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem piece_scalar (p k F R S X d L a V : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hF : Γ ⊢[PRAAx] le one F) :
    let q := pw p k
    Γ ⊢[PRAAx] piece p k F R S X d L (scalarVector q F a V) ≐
      scalarVector q F a (piece p k F R S X d L V) := by
  intro q
  unfold piece
  refine (scalar_right_congr _ _ _ (monic_scalar_right _ _ _ _ _ _ _ hq hF)).eqTrans ?_
  refine (scalar_vector_multiply _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_
    (scalar_vector_multiply _ _ _ _ _ hq).eqSymm)
  ipra_rw [mul_comm (weight p k d L) a] using [subst_scalarVector]

/-- The prefactor vector Y can be an arbitrary code. When v exceeds
the target, both the Cauchy term and the hit count vanish. -/
theorem weighted_address (p k F R S X d U L H v Y P V h t : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (ht : Γ ⊢[PRAAx] lt t (wordLength d U)) :
    let q := pw p k
    let N := wordLength d U
    let W := jetMonomial q F N v Y
    let A := degreeList d U q F P V h
    let T := jetPiece p k F R S X d N L A
    let mul := monicMul q F R S
    Γ ⊢[PRAAx] mul H (entry (jetMul q F R S N W T) t) ≐
      scalarVector q F (gradedFrequency d U P h v t)
        (mul H (mul Y (piece p k F R S X d L V))) := by
  intro q N W A T mul
  ipra_cases (lt_or_le t v) as [before,live] with [hq,hF,ht]
  · have zero := no_hit_before d U P h v t before
    refine (product_congr _ _ _ (.eqRefl H)
      (jet_monomial_mul_before q F R S N v Y T t ht before)).eqTrans ?_
    ipra_rw [zero] using [subst_scalarVector]
    exact (empty_product q F R S H).eqTrans (scale_by_zero _ _ _).eqSymm
  · have hr := lt_of_le_of_lt (Common.monus_le_self t v) ht
    have coeff := (jet_piece_at p k F R S X d N L A (monus t v) hr).eqTrans
      (show _ ⊢[PRAAx] _ ≐ scalarVector q F (gradedFrequency d U P h v t) (piece p k F R S X d L V) from by
        unfold A
        ipra_rw [shifted_list_at _ _ _ _ _ _ _ _ _ hq ht live] using [subst_piece]
        exact piece_scalar _ _ _ _ _ _ _ _ _ _ hq hF)
    have read := (jet_monomial_mul_at q F R S N v Y T t hq ht live).eqTrans
      ((product_congr _ _ _ (.eqRefl Y) coeff).eqTrans (monic_scalar_right _ _ _ _ _ _ _ hq hF))
    exact (product_congr _ _ _ (.eqRefl H) read).eqTrans (monic_scalar_right _ _ _ _ _ _ _ hq hF)

#print axioms piece_scalar
#print axioms weighted_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
