import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedActionTranslation

/-! # Recovering coarse sums by translating the identity fibre

For each invertible label at depth one, the prescribed lift sends
the identity fibre bijectively onto the chosen fibre. A multiplicative
action therefore needs just one normalized sum, even when the action
is defined on singular matrices as well. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 27800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixAverages (fiberOperator subst_fiberOperator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {p d a h m y x l : PTm n}

def identityOperator (A : PTm 2) (p d a h c m y : PTm n) :=
  coarseOperator deepLifts A p d (keyCount p a d h) (listedLiftArgs p a d h) c m y (unit p d)

def coarseLift (p d a h x : PTm n) := changeBase p (pw p (signatureDepth a d h)) d d x

ipra_subst identityOperator [subst_coarseOperator,subst_keyCount,subst_listedLiftArgs,subst_unit]
ipra_subst coarseLift [subst_changeBase,subst_signatureDepth,subst_ap2]

theorem coarseOperator.translate (c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (bx : Γ ⊢[PRAAx] basisChange p d x l)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a d h)) d m y) :
    Γ ⊢[PRAAx] matEq
      (coarseOperator deepLifts A p d (keyCount p a d h) (listedLiftArgs p a d h) c m y x)
      (matMul (inst2 A (coarseLift p d a h x) y) (identityOperator A p d a h c m y) m m m) m m := by
  have hq := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a d h))
  have b := coarseTag.lift a h hp bx
  have tr := carriesIndex.action hq b.andE₁ act (coarseTag.carries hp b.andE₁)
  have scaled := matEq_trans (scaleMat_congr_matEq (rationalEq_refl c) tr)
    (matEq_symm (scaleMat_mul_left _ _ _ _ _ _))
  let z := coarseData p a d h
  let X := coarseLift p d a h x
  let F := fiberOperator (coarseTag deepLifts) A (keyCount p a d h) z
  change Γ ⊢[PRAAx] matEq (F (inst2 (coarseTag deepLifts) X z) c m y)
    (matMul (inst2 A X y)
      (F (inst2 (coarseTag deepLifts) (unit (pw p (signatureDepth a d h)) d) z) c m y) m m m) m m at scaled
  unfold F at scaled
  ipra_rw [b.andE₂,coarseTag.identity a d h hp] at scaled using
    [subst_matEq,subst_matMul,subst_fiberOperator]
  exact scaled

#print axioms coarseOperator.translate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
