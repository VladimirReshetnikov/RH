import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPool
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion

/-! # A cyclic pool with a separately normalized comparison map

The tested columns use B and the differences for W. The estimates
may instead use A and the differences for T. It suffices to
intertwine the two maps after applying their differences. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalLocalInversion (scalarMat scaleMat scaleMat_eq_mul_right scaleMat_mul_right)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def compareColumns (A B T W C m s k f : PTm n) :=
  matEq (matMul (matMul B (product W k f) m k k) C m k s)
    (matMul A (product T s f) m s s) m s

def comparisonSection (H T C s k i f : PTm n) :=
  matMul C (matMul (sections T s i f) (sourceProjection H T s f) s s s) k s s

theorem intertwine {A B T W C m s k f : PTm n}
    (factor : Γ ⊢[PRAAx] matEq (matMul B C m k s) A m s)
    (action : Γ ⊢[PRAAx] matEq (matMul (product W k f) C k k s)
      (matMul C (product T s f) k s s) k s) :
    Γ ⊢[PRAAx] compareColumns A B T W C m s k f := by
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
  refine matEq_trans (matMul_congr_right B m k s action) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left _ m s s factor)

theorem scaled_columns (T f : PTm n) {A B c m s : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (scaleMat c B m s) A m s) :
    Γ ⊢[PRAAx] compareColumns A B T T (scalarMat c s) m s s f := by
  let D := product T s f
  refine matEq_trans (matEq_symm (scaleMat_eq_mul_right c (matMul B D m s s) m s)) ?_
  exact matEq_trans (matEq_symm (scaleMat_mul_right c B D m s s)) (matMul_congr_left D m s s eq)

theorem comparison_span (P : PTm n) {H A B T W C m s k i f : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hi : Γ ⊢[PRAAx] le one i) (e : Γ ⊢[PRAAx] commuting T s f)
    (per : Γ ⊢[PRAAx] periodic T s i f)
    (h : Γ ⊢[PRAAx] compareColumns A B T W C m s k f) :
    let Q := sourceProjection H T s f
    Γ ⊢[PRAAx] matEq (matMul (candidates P B W m k f) (comparisonSection H T C s k i f) m k s)
      (matMul P (matMul A Q m s s) m m s) m s := by
  intro Q
  let R := matMul (sections T s i f) Q s s s
  have map : Γ ⊢[PRAAx] matEq (matMul (candidates P B W m k f) C m k s)
      (candidates P A T m s f) m s :=
    matEq_trans (matMul_assoc P _ C m m k s) (matMul_congr_right P m m s h)
  refine matEq_trans (matEq_symm (matMul_assoc _ C R m k s s)) ?_
  exact matEq_trans (matMul_congr_left R m s s map) (candidates_span H P A T m s i f hs hp hi e per)

#print axioms scaled_columns
#print axioms comparison_span

end LeanProofs.IPRA.Analysis.RationalCyclicAction
