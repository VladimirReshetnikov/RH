import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedClearing

/-! # Clearing after moving a scalar to the projection

The input need only have the required scalar factor after applying the
cyclic differences. Move this factor to the projection before estimating
the clearing cost. If the resulting projection is integral in the chosen
frame, the remaining input alone bounds the cost. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns leftInverse)
open RationalLocalClearing (clearCost cost_integral_left)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p R A H P Z T W c L m s f : PTm n}

theorem projected_cost_of_integral_projection (Z F s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns H m m)
    (ra : Γ ⊢[PRAAx] matEq R (matMul A H L m m) L m) (ha : Γ ⊢[PRAAx] integralRect p A L m)
    (hproj : Γ ⊢[PRAAx] integralRect p (localMap H P H m m) m m) :
    Γ ⊢[PRAAx] le (clearCost p (matMul R (localMap P Z F m s) L m s) L s)
      (clearCost p (localMap H Z F m s) m s) :=
  le_trans (projected_cost_product hp rank ra ha) (cost_integral_left _ _ _ _ _ _ hp hproj)

theorem scaled_candidates (P : PTm n)
    (hw : Γ ⊢[PRAAx] matEq (matMul Z (product T s f) m s s) (scaleMat c W m s) m s) :
    Γ ⊢[PRAAx] matEq (candidates P Z T m s f) (matMul (scaleMat c P m m) W m m s) m s :=
  matEq_trans (matMul_congr_right P m m s hw)
    (matEq_trans (scaleMat_mul_left c P W m m s) (matEq_symm (scaleMat_mul_right c P W m m s)))

theorem scaled_projected_cost (F : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns H m m)
    (ra : Γ ⊢[PRAAx] matEq R (matMul A H L m m) L m) (ha : Γ ⊢[PRAAx] integralRect p A L m)
    (hw : Γ ⊢[PRAAx] matEq (matMul Z (product T s f) m s s) (scaleMat c W m s) m s)
    (hproj : Γ ⊢[PRAAx] integralRect p (localMap H (scaleMat c P m m) H m m) m m) :
    Γ ⊢[PRAAx] le (clearCost p
      (matMul R (matMul (candidates P Z T m s f) (leftInverse F s s) m s s) L m s) L s)
      (clearCost p (localMap H W F m s) m s) := by
  have eq := matMul_congr_right R L m s
    (matMul_congr_left (leftInverse F s s) m s s (scaled_candidates P hw))
  exact le_congr (clearCost_congr_matEq _ _ _ _ _ hp eq).eqSymm (.eqRefl _)
    (projected_cost_of_integral_projection W F s hp rank ra ha hproj)

#print axioms projected_cost_of_integral_projection
#print axioms scaled_candidates
#print axioms scaled_projected_cost

end LeanProofs.IPRA.Analysis.RationalCyclicAction
