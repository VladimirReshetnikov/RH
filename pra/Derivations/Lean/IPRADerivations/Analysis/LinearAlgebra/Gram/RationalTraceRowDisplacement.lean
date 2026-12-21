import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRowCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts

/-! # Preserve a row congruence when the upper rows move by multiples of q

Keep the coefficient matrix and subtract its product with the
displacement from the quotient. This preserves the lower rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.EntryCongruence

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_add integer_neg)
open RationalLocalExceptional (matMul_add_right matMul_neg_right)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_right scaleMat_mul_left)
open RationalBlockPartitions (matAdd_vcatMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {r f q k R S D : PTm n} {a : EntryCongruence n}

def displaced (a : EntryCongruence n) (D k r f q : PTm n) : EntryCongruence n :=
  let H := matMul a.combination D f r k
  ⟨matAdd a.top (scaleMat (natCode q) D r k) r k, a.combination,
    matAdd (matNeg H f k) a.quotient f k⟩

private theorem balance (C D q f r k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul C (scaleMat (natCode q) D r k) f r k)
      (matMul (border q f) (matMul C D f r k) f f k) f k :=
  matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (matEq_symm
    (matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ f k))))

private theorem cancel_middle (X Y Z f k : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd X Y f k) (matAdd (matNeg Y f k) Z f k) f k)
      (matAdd X Z f k) f k := by
  refine matEq_trans (matAdd_assoc _ _ _ _ _) (matAdd_congr_matEq (matEq_refl _ _ _) ?_)
  exact matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _))
    (matEq_trans (matAdd_congr_matEq (matAdd_neg_cancel _ _ _) (matEq_refl _ _ _))
      (matAdd_zero_left _ _ _))

theorem check_displaced (ok : Γ ⊢[PRAAx] a.check R k r f q)
    (int : Γ ⊢[PRAAx] integerRect D r k)
    (move : Γ ⊢[PRAAx] matEq S
      (matAdd R (vcatMat (scaleMat (natCode q) D r k) (zeroMat f k) r f k) (r+f) k) (r+f) k) :
    Γ ⊢[PRAAx] (a.displaced D k r f q).check S k r f q := by
  dsimp only [check] at ok
  ipra_rcases ok as ⟨top,comb,quot,eq⟩
  refine .andI (integer_add top (integer_scale q int)) (.andI comb
    (.andI (integer_add (integer_neg (integer_mul comb int)) quot) ?_))
  refine matEq_trans move (matEq_trans (matAdd_congr_matEq eq (matEq_refl _ _ _))
    (matEq_trans (matAdd_vcatMat _ _ _ _ _ _ _) (matEq_vcatMat (matEq_refl _ _ _) ?_)))
  refine matEq_trans (matAdd_zero_right _ _ _) (matEq_symm ?_)
  refine matEq_trans (matAdd_congr_matEq (matMul_add_right _ _ _ _ _ _) (matMul_add_right _ _ _ _ _ _)) ?_
  exact matEq_trans (matAdd_congr_matEq
    (matAdd_congr_matEq (matEq_refl _ _ _) (balance _ _ _ _ _ _))
    (matAdd_congr_matEq (matMul_neg_right _ _ _ _ _) (matEq_refl _ _ _))) (cancel_middle _ _ _ _ _)

#print axioms check_displaced

end LeanProofs.IPRA.Analysis.PairedDiscriminants.EntryCongruence
