import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedActionFixed
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFixed

/-! # Invariance of the identity sum at the coarse level

Every deep matrix reducing to the identity is a basis change.
Its left translation permutes precisely the terms of the
identity sum, so it fixes every column of that sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 24100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (subst_matEq subst_matMul)
open RationalMatrixFamilies (selectedFixed subst_selectedFixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {p d a h m y X : PTm n}

def kernelFixed (A : PTm 2) (p d a h m y W : PTm n) :=
  selectedFixed (coarseTag deepLifts) A (keyCount p a d h) m (coarseData p a d h) y (unit p d) W

ipra_subst kernelFixed [subst_selectedFixed,subst_keyCount,subst_coarseData,subst_unit]

theorem coarseTag.kernelUnit (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a d h))
    (hit : Γ ⊢[PRAAx] inst2 (coarseTag deepLifts) X (coarseData p a d h) ≐ unit p d) :
    let Q := pw p (signatureDepth a d h)
    Γ ⊢[PRAAx] basisChange Q d X (frameInverse Q d d X) :=
  basisChange_lift hp.andE₁ (signatureDepth_pos a d h) hx
    ((coarseTag.reduce hp hx).eqSymm.eqTrans hit) (basisChange_unit d hp.andE₁)

theorem coarseTag.fixedSum (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a d h)) d m y) :
    let Q := pw p (signatureDepth a d h)
    Γ ⊢[PRAAx] kernelFixed A p d a h m y
      (actionFiber (coarseTag deepLifts) A Q d m y (coarseData p a d h) (unit Q d)) := by
  dsimp only
  unfold kernelFixed selectedFixed
  ipra_enter [hx,hit] with [hp,act] using [Fermat.subst_prime,subst_multiplicativeAction,
    subst_signatureDepth,subst_keyCount,subst_coarseData,subst_unit,subst_matEq,subst_matMul,
    subst_actionFiber,subst_inst2,subst_ap2]
  ipra_scope X _ _ shifting [a,d,h]
  have hq := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a' d' h'))
  have bx := coarseTag.kernelUnit hp hx hit
  exact carriesIndex.fixes hq bx act (coarseTag.carries hp bx)
    (hit.eqTrans (coarseTag.identity a' d' h' hp).eqSymm)

#print axioms coarseTag.kernelUnit
#print axioms coarseTag.fixedSum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
