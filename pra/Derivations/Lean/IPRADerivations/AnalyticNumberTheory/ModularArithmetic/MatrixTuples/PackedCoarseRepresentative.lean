import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseAction

/-! # Independence of the representative of a coarse fibre

Every invertible representative sends the identity fibre onto
the selected fibre. Acting on the identity sum therefore depends
only on the reduction of the representative modulo the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 27800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalDivision (rationalEq_refl)
open RationalGreedySubspaceSelection (subst_matSum)
open RationalLocalInversion (scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra (matEq matMul matEq_trans matEq_symm subst_matEq subst_matMul)
open RationalMatrixFamilies (subst_arguments)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {p d a h m y X Y L K : PTm n}

theorem coarseOperator.of_representative (c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a d h)) d m y)
    (bx : Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a d h)) d X L) :
    Γ ⊢[PRAAx] matEq
      (coarseOperator deepLifts A p d (keyCount p a d h) (listedLiftArgs p a d h) c m y
        (inst2 (coarseTag deepLifts) X (coarseData p a d h)))
      (matMul (inst2 A X y) (identityOperator A p d a h c m y) m m m) m m := by
  have hq := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a d h))
  have tr := carriesIndex.action hq bx act (coarseTag.carries hp bx)
  unfold actionFiber at tr
  ipra_rw [coarseTag.identity a d h hp] at tr using
    [subst_matEq,subst_matMul,subst_matSum,subst_arguments]
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl c) tr)
    (matEq_symm (scaleMat_mul_left _ _ _ _ _ _))

theorem identityOperator.congr_lifts (c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a d h)) d m y)
    (bx : Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a d h)) d X L)
    (by' : Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a d h)) d Y K)
    (e : Γ ⊢[PRAAx] changeBase (pw p (signatureDepth a d h)) p d d X ≐
      changeBase (pw p (signatureDepth a d h)) p d d Y) :
    let J := identityOperator A p d a h c m y
    Γ ⊢[PRAAx] matEq (matMul (inst2 A X y) J m m m) (matMul (inst2 A Y y) J m m m) m m := by
  have tag := (coarseTag.reduce hp bx.andE₁).eqTrans (e.eqTrans (coarseTag.reduce hp by'.andE₁).eqSymm)
  have left := coarseOperator.of_representative c hp act bx
  ipra_rw [tag] at left using [subst_matEq,subst_coarseOperator]
  exact matEq_trans (matEq_symm left) (coarseOperator.of_representative c hp act by')

#print axioms coarseOperator.of_representative
#print axioms identityOperator.congr_lifts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
