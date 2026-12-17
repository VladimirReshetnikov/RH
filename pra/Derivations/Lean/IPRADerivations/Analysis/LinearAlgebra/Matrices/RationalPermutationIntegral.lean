import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationLength

/-! # Local integrality along permuted columns

When A intertwines the column action with an integral operator D,
the image of each permuted column is D times the original image. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec)
open RationalPermutationSum (permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q : PTm 2} {A D U W L m N z j ℓ : PTm n}

theorem column_integral (perm : Γ ⊢[PRAAx] permutes p q N z)
    (h : Γ ⊢[PRAAx] matEq (matMul U W m m N) (matMul W (matrix p N z) m N N) m N)
    (hj : Γ ⊢[PRAAx] lt j N) (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    (eq : Γ ⊢[PRAAx] matEq (matMul A U L m m) (matMul D A L L m) L m)
    (int : Γ ⊢[PRAAx] integralRect ℓ D L L)
    (seed : Γ ⊢[PRAAx] integralRect ℓ (matMul A (colVec W m j) L m one) L one) :
    Γ ⊢[PRAAx] integralRect ℓ (matMul A (colVec W m (inst2 q j z)) L m one) L one := by
  let v := colVec W m j
  refine integralRect_congr_matEq _ _ _ _ _ primeℓ (wellFormedRect_matMul _ _ _ _ _) ?_
    (integralRect_matMul _ _ _ _ _ _ primeℓ int seed)
  exact matEq_trans (matMul_congr_right A L m one (matEq_symm (column_action perm h hj)))
    (matEq_trans (matEq_symm (matMul_assoc A U v L m m one))
      (matEq_trans (matMul_congr_left v L m one eq) (matMul_assoc D A v L L m one)))

#print axioms column_integral

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
