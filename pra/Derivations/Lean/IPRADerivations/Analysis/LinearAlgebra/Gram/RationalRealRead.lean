import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairBlocks

/-! # Reading a fixed basis and its imaginary translate

The map R = L (I + C) reads twice the fixed coordinate and kills
the other summand. Since A² = −I, the map −R A does the reverse. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (block_rows)
open RationalBlockTriangular (zeroMat matAdd matNeg matAdd_congr_matEq matAdd_neg_cancel
  matAdd_zero_right matNeg_congr_matEq matEq_vcatMat matEq_hcatMat matMul_vcat_left matMul_zero_right)
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl)
open RationalKernelProduct (scalar_rows)
open RationalLocalDefect (matEq_identityMat_blockDiag matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalSelectedTests (scale_vcat scale_hcat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C J L h f : PTm n}

theorem border_rows (N p q : PTm n) :
    Γ ⊢[PRAAx] matEq (border N (p+q))
      (vcatMat (hcatMat (border N p) (zeroMat p q) p p q)
        (hcatMat (zeroMat q p) (border N q) q p q) p q (p+q)) (p+q) (p+q) := by
  have rows := matEq_trans (matEq_identityMat_blockDiag (Γ := Γ) p q) (block_rows _ _ p q)
  have vanish (m k : PTm n) :
      Γ ⊢[PRAAx] matEq (scaleMat (natCode N) (zeroMat m k) m k) (zeroMat m k) m k :=
    matEq_trans (matEq_symm (scalar_rows N _ k m)) (matMul_zero_right m m k _)
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) rows)
    (matEq_trans (scale_vcat _ _ _ p q (p+q)) (matEq_vcatMat ?_ ?_))
  · exact matEq_trans (scale_hcat _ _ _ p p q) (matEq_hcatMat (matEq_refl _ p p) (vanish p q))
  · exact matEq_trans (scale_hcat _ _ _ q p q) (matEq_hcatMat (vanish q p) (matEq_refl _ q q))

theorem real_read
    (sq : Γ ⊢[PRAAx] matEq (matMul A A h h h) (matNeg (identityMat h) h h) h h)
    (fix : Γ ⊢[PRAAx] matEq (matMul C J h h f) J h f)
    (anti : Γ ⊢[PRAAx] matEq (matMul C (matMul A J h h f) h h f)
      (matNeg (matMul A J h h f) h f) h f)
    (inv : Γ ⊢[PRAAx] matEq (matMul L J f h f) (identityMat f) f f) :
    let R := matMul L (matAdd (identityMat h) C h h) f h h
    Γ ⊢[PRAAx] matEq (matMul (vcatMat R (matNeg (matMul R A f h h) f h) f f h)
      (hcatMat J (matMul A J h h f) h f f) (f+f) h (f+f)) (border two (f+f)) (f+f) (f+f) := by
  intro R
  let K := matMul A J h h f
  let S := matNeg (matMul R A f h h) f h
  have top : Γ ⊢[PRAAx] matEq (matMul R J f h f) (border two f) f f := by
    have sum := matEq_trans (matMul_add_left (identityMat h) C J h h f)
      (matAdd_congr_matEq (matMul_id_left J h f) fix)
    refine matEq_trans (matMul_assoc L _ J f h h f) (matEq_trans (matMul_congr_right L f h f sum) ?_)
    exact matEq_trans (matMul_add_right L J J f h f) (matEq_trans (matAdd_congr_matEq inv inv)
      (matEq_symm (double_matrix _ f f)))
  have upper : Γ ⊢[PRAAx] matEq (matMul R K f h f) (zeroMat f f) f f := by
    have sum := matEq_trans (matMul_add_left (identityMat h) C K h h f)
      (matEq_trans (matAdd_congr_matEq (matMul_id_left K h f) anti) (matAdd_neg_cancel K h f))
    exact matEq_trans (matMul_assoc L _ K f h h f)
      (matEq_trans (matMul_congr_right L f h f sum) (matMul_zero_right f h f L))
  have lower : Γ ⊢[PRAAx] matEq (matMul S J f h f) (zeroMat f f) f f := by
    refine matEq_trans (matMul_neg_left _ J f h f)
      (matEq_trans (matNeg_congr_matEq (matEq_trans (matMul_assoc R A J f h h f) upper)) ?_)
    exact matEq_symm (matEq_eq_matNeg_of_matAdd_zero (matAdd_zero_right _ f f))
  have bot : Γ ⊢[PRAAx] matEq (matMul S K f h f) (border two f) f f := by
    have twice := matEq_trans (matEq_symm (matMul_assoc A A J h h h f))
      (matEq_trans (matMul_congr_left J h h f sq)
        (matEq_trans (matMul_neg_left _ J h h f) (matNeg_congr_matEq (matMul_id_left J h f))))
    have val := matEq_trans (matMul_assoc R A K f h h f)
      (matEq_trans (matMul_congr_right R f h f twice) (matMul_neg_right R J f h f))
    refine matEq_trans (matMul_neg_left _ K f h f) (matEq_trans (matNeg_congr_matEq val) ?_)
    exact matEq_trans (matEq_symm (matEq_eq_matNeg_of_matAdd_zero (matAdd_neg_cancel _ f f))) top
  refine matEq_trans (matMul_vcat_left R S _ f f h (f+f)) (matEq_trans ?_ (matEq_symm (border_rows two f f)))
  exact matEq_vcatMat (matEq_trans (matMul_hcat_right R J K f h f f) (matEq_hcatMat top upper))
    (matEq_trans (matMul_hcat_right S J K f h f f) (matEq_hcatMat lower bot))

#print axioms border_rows
#print axioms real_read

end LeanProofs.IPRA.Analysis.RationalCoupled
