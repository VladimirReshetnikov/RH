import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphDefect
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Reading the last coordinates of a scaled frame -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat subMat)
open RationalBlockPartitions (bot lower)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_refl)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y h d r : PTm n}

theorem last_reader (p h : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (zeroMat h p) (identityMat h) h p h)
      (subMat (identityMat (p+h)) p zero h (p+h)) h (p+h) :=
  matEq_trans (matEq_symm (matMul_id_right (lower p h) h (p+h)))
    (matEq_trans (matMul_congr_right _ h (p+h) (p+h) (matEq_vcat_subMat _ p h (p+h)))
      (bot _ _ p h (p+h)))

theorem frame_reader (x z : Coordinates n) (N p : PTm n)
    (last : Γ ⊢[PRAAx] matEq (matMul z.negPart Y h d (r+h))
      (subMat (identityMat (r+h)) r zero h (r+h)) h (r+h)) :
    let X := scaleMat (natCode N) Y d (r+h)
    let S := matMul (x.exchangeWith z p h d) X (p+h) d (r+h)
    let L := hcatMat (zeroMat h p) (identityMat h) h p h
    Γ ⊢[PRAAx] matEq (matMul L S h (p+h) (r+h))
      (scaleMat (natCode N) (subMat (identityMat (r+h)) r zero h (r+h)) h (r+h)) h (r+h) := by
  intro X S L
  refine matEq_trans (matEq_symm (matMul_assoc L (x.exchangeWith z p h d) X h (p+h) d (r+h)))
    (matEq_trans (matMul_congr_left X h d (r+h) (bot x.pos z.negPart p h d)) ?_)
  exact matEq_trans (scaleMat_mul_left _ z.negPart Y h d (r+h))
    (scaleMat_congr_matEq (rationalEq_refl _) last)

#print axioms last_reader
#print axioms frame_reader

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
