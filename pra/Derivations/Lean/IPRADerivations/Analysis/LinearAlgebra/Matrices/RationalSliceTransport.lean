import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedGraph
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredInverse

/-! # Transport polynomial coefficients through a local lattice

The maps for the individual degrees can differ. Any right change B
making W B integral works for all slices at once, even when B has
denominators. Apply this to the inverse of the local row basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 24400

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDivision (rationalEq_refl)
open RationalFullRankSolver (fullColumns)
open RationalIntegralColumns (weightedTail weightedRow)
open RationalLocalInversion (integral_scale_at)
open RationalMatrixScaling (scaleMat scaleMat_mul_right scaleMat_congr_matEq wellFormedRect_scaleMat)
open RationalMatrixAlgebra
open RationalMeasuredLattice (inverse_spec localInverse)
open RationalWeightedLocal (subst_weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q A E W B L h k r d : PTm n}

theorem integral_slice_image (hp : Γ ⊢[PRAAx] prime p)
    (map : Γ ⊢[PRAAx] integralRect p (scaleMat q E h L) h L)
    (eq : Γ ⊢[PRAAx] matEq A (matMul E W h L k) h k)
    (basis : Γ ⊢[PRAAx] integralRect p (matMul W B L k r) L r) :
    Γ ⊢[PRAAx] integralRect p (scaleMat q (matMul A B h k r) h r) h r := by
  have im := integralRect_matMul _ _ _ _ _ _ hp map basis
  refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _) ?_ im
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _)
    (matEq_trans (matMul_congr_left B h k r eq) (matMul_assoc E W B h L k r)))
    (matEq_symm (scaleMat_mul_right _ _ _ _ _ _))

theorem weighted_images (hp : Γ ⊢[PRAAx] prime p)
    (maps : Γ ⊢[PRAAx] sliceMaps p q A E W h L k d)
    (basis : Γ ⊢[PRAAx] integralRect p (matMul W B L k r) L r) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable A B h k r d) h zero r d := by
  unfold weightedTail weightedRow RationalWeightedLocal.coefficients
  ipra_enter [hi,hj,_low,hu] with [hp,maps,basis] using [subst_prime,subst_sliceMaps,
    subst_integralRect,subst_matMul,subst_weighted,subst_entry,subst_cell,subst_changeTable]
  ipra_rcases sliceMaps_at maps hu as ⟨map,eq⟩
  have im := integral_slice_image hp map eq basis
  exact RationalWeightedLocal.congr _ (.eqRefl _) (changeTable_at _ _ _ hi hj hu)
    (integral_scale_at im hi hj)

theorem weighted_local_inverse (hp : Γ ⊢[PRAAx] prime p)
    (maps : Γ ⊢[PRAAx] sliceMaps p q A E W h L k d)
    (rank : Γ ⊢[PRAAx] fullColumns W L k) :
    Γ ⊢[PRAAx] weightedTail p q
      (changeTable A (localInverse p W L k) h k k d) h zero k d :=
  weighted_images hp maps (inverse_spec hp rank).andE₁

#print axioms integral_slice_image
#print axioms weighted_images
#print axioms weighted_local_inverse

end LeanProofs.IPRA.Analysis.RationalGraphColumns
