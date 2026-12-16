import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrimeGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrimeDual
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualCriterion

/-! # Dual witnesses for prime-power trace blocks

Write p = m+1. The product of pI−J with I+J is pI, and the
second factor is a Gram matrix with all diagonal entries two.
Tensor with the scalar block for the remaining power of p. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open RationalBorderScale (border)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m p : PTm n}

def primeForm (p m : PTm n) := matSub (border p m) (allOnes m) m m

def powerForm (p m e : PTm n) :=
  let a := pw p e
  matKron (border a a) (primeForm p m) a a m m

def powerFrame (p m e : PTm n) :=
  let a := pw p e
  matKron (identityMat a) (augmented m) a a (m+one) m

theorem prime_witness (hp : Γ ⊢[PRAAx] le two p) (size : Γ ⊢[PRAAx] p ≐ m+one) :
    Γ ⊢[PRAAx] dualWitness (primeForm p m) (augmented m) m (m+one) p := by
  refine .andI (by ipra_le! with [hp]) (.andI ?_ (augmented_cap hp m))
  exact matEq_trans (matMul_congr_right _ m m m (augmented_gram m))
    (rank_one_inverse size (allOnes_square m))

theorem power_witness (e : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (size : Γ ⊢[PRAAx] p ≐ m+one) :
    Γ ⊢[PRAAx] dualWitness (powerForm p m e) (powerFrame p m e)
      (pw p e*m) (pw p e*(m+one)) (pw p e*p) :=
  dual_tensor (dual_scalar (pw p e) (pw_one_le (by ipra_le! with [hp]) e)) (prime_witness hp size)

#print axioms prime_witness
#print axioms power_witness

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
