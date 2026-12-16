import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Writing a scaled Gram matrix as two cross terms

Doubling the rows recovers the original form. If the form is
symmetric, the resulting half pairing is symmetric as well. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (border border_abs)
open RationalCoupled (halfId subst_halfId double_matrix)
open RationalDivision (rationalEq_refl)
open RationalKernelProduct (scalar_rows cancel_left)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric transpose_matAdd transpose_scaleMat)
open RationalMetricPairing (pairing)
open RationalPositiveDefiniteInverse (ratInv_mul_right symmetric_of_matEq_transpose symmetric_to_matEq_transpose)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T h : PTm n}

def halfRows (T Y h d : PTm n) := matMul (halfId h) (matMul T Y h h d) h h d

ipra_subst halfRows [subst_halfId,subst_matMul]

theorem double_rows (T Y h d : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (halfRows T Y h d) (halfRows T Y h d) h d) (matMul T Y h h d) h d := by
  let L := halfRows T Y h d
  have nz := nonzero_of_abs (pw_one_le (Γ := Γ) Common.one_le_two h) (border_abs two h)
  refine matEq_trans (matEq_symm (matEq_trans (scalar_rows two L d h) (double_matrix L h d))) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ (halfId h) _ h h h d))
    (matEq_trans (matMul_congr_left _ h h d (ratInv_mul_right _ _ nz)) (matMul_id_left _ h d))

theorem double_pairing (T N X Y h d : PTm n) :
    let A := scaleMat (natCode N) X h d
    let B := matMul (transpose A h d) (halfRows T Y h d) d h d
    Γ ⊢[PRAAx] matEq (matAdd B B d d) (pairing (scaleMat (natCode N) T h h) X Y h d) d d := by
  intro A B
  let L := halfRows T Y h d
  let R := transpose X h d
  have move := matEq_trans (matMul_congr_left T d h h (transpose_scaleMat (Γ := Γ) (natCode N) X h d))
    (matEq_trans (scaleMat_mul_right _ R T d h h) (matEq_symm (scaleMat_mul_left _ R T d h h)))
  refine matEq_trans (matEq_symm (matMul_add_right _ L L d h d)) ?_
  exact matEq_trans (matMul_congr_right _ d h d (double_rows T Y h d))
    (matEq_trans (matEq_symm (matMul_assoc _ T Y d h h d)) (matMul_congr_left Y d h d move))

theorem half_gram (N Y d : PTm n) (st : Γ ⊢[PRAAx] symmetric T h) :
    let A := scaleMat (natCode N) Y h d
    let L := halfRows T Y h d
    Γ ⊢[PRAAx] matEq (metricGram (scaleMat (natCode N) T h h) Y h d)
      (matAdd (matMul (transpose A h d) L d h d) (matMul (transpose L h d) A d h d) d d) d d := by
  intro A L
  let B := matMul (transpose A h d) L d h d
  have twice := double_pairing (Γ := Γ) T N Y Y h d
  have scaled := symmetric_of_matEq_transpose (matEq_trans (transpose_scaleMat (natCode N) T h h)
    (scaleMat_congr_matEq (rationalEq_refl _) (symmetric_to_matEq_transpose st)))
  have sym := symmetric_to_matEq_transpose (metricGram_symmetric _ Y h d scaled)
  have nz := nonzero_of_abs (pw_one_le (Γ := Γ) Common.one_le_two d) (border_abs two d)
  have flip := matEq_trans (transpose_matMul (Γ := Γ) (transpose A h d) L d h d)
    (matMul_congr_right _ d h d (transpose_transpose A h d))
  refine matEq_trans (matEq_symm twice) (matAdd_congr_matEq (matEq_refl B d d) (matEq_trans ?_ flip))
  have add (P : PTm n) := matEq_trans (scalar_rows (Γ := Γ) two P d d) (double_matrix P d d)
  refine cancel_left nz (matEq_trans (matEq_trans (add B) twice) (matEq_symm ?_))
  exact matEq_trans (add _) (matEq_trans (matEq_symm (transpose_matAdd B B d d))
    (matEq_trans (transpose_congr_matEq twice) sym))

#print axioms double_rows
#print axioms double_pairing
#print axioms half_gram

end LeanProofs.IPRA.Analysis.RationalMetricGraph
