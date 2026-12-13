import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadSum

/-! Evaluate the full lifted determinant. The degree and congruence hypotheses concern only individual matrix entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalFiniteProduct (qprod product_zero product_succ subst_qprod)
open GaussianRationalFiniteSum (sum subst_sum)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound count subst_count)
open GaussianScalarDeterminant (factorBody factorData subst_factorData factor_body_at rawProduct
  subst_rawProduct signedBody signedTerm signed_body_at scalarDet scalar_leibniz)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueDeterminant (termsData subst_termsData signBody productBody
  sign_body_at product_body_at signTerm subst_signTerm productTerm subst_productTerm residueDeterminant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem realize_det (p F S H z d A B m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (room : Γ ⊢[PRAAx] lt (m*d) F)
    (h : Γ ⊢[PRAAx] cells p F H z d A B m) :
    Γ ⊢[PRAAx] realizes p F H z (m*d) (liftDet p F S H A m) (scalarDet B m) := by
  ipra_rw [det_as_sum p F S H A m,scalar_leibniz B m] using [subst_realizes]
  refine realize_sum signBody productBody GaussianScalarDeterminant.signedBody
    p F H z (count m) (data p F S H A m) (pairT B m) (m*d) hp ?_
  ipra_enter [_hu] with [hp,room,h] using [subst_prime,subst_cells,subst_value,
    subst_low,subst_visibleNat,subst_qAgrees,subst_data,subst_count]
  exact signed_word _ _ _ _ _ _ _ _ _ _ hp room h

#print axioms realize_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
