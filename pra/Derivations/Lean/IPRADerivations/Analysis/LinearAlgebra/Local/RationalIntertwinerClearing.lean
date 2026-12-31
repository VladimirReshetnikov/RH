import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNilpotentClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # One denominator bound for all powers of an intertwined operator

If YB = BX and BC = I with B and X locally integral, then Y^j = BX^j C.
Only C contributes to the denominator, so one power of a matrix
nilpotent modulo p clears the entire family. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (power power_integral power_intertwine)
open RationalLocalInversion (clearMatExp)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p T m e B C X Y : PTm n}

theorem intertwiner_clears (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (nil : Γ ⊢[PRAAx] nilpotentAt p T m e) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (inter : Γ ⊢[PRAAx] matEq (matMul Y B m m m) (matMul B X m m m) m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul B C m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (power T m (clearMatExp p C m m * e)) (power Y m j) m m m) m m := by
  have eq := matEq_trans (matEq_symm (matMul_inverse_pair_right (power Y m j) m inv))
    (matMul_congr_left C m m m (power_intertwine j inter))
  have pref := integralRect_matMul _ _ _ _ _ _ hp ib (power_integral p X m j hp ix)
  have low := of_equal hp eq (integral_left hp pref (clear_bound C m m hp))
  have gain := power_bound (clearMatExp p C m m) hp nil
  refine integral_of_bound hp (wellFormedRect_matMul _ _ _ _ _)
    (change_bound ?_ (product hp gain low))
  let d := clearMatExp p C m m
  change Γ ⊢[PRAAx] zero + (zero+d) ≐ (d+zero) + zero
  ipra_ring

#print axioms intertwiner_clears

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
