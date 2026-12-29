import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximateInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Correcting a chart inverse while preserving its precision

Multiplying AB ≡ I on the left by an integral left inverse Z gives
B ≡ Z. For square A, the right inverse computed from the reduction
modulo p thus agrees with B to the full input precision. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIndependentColumns (right_of_equal_width)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s A B Z m r : PTm n}

theorem left_inverse_modAt (hp : Γ ⊢[PRAAx] prime p)
    (iz : Γ ⊢[PRAAx] integralRect p Z r m)
    (za : Γ ⊢[PRAAx] matEq (matMul Z A r m r) (identityMat r) r r)
    (ab : Γ ⊢[PRAAx] modAt p s (matMul A B m r m) (identityMat m) m m) :
    Γ ⊢[PRAAx] modAt p s Z B r m :=
  congrAt hp (leftAt hp iz (symmAt hp ab)) (matEq_symm (matMul_id_right Z r m))
    (matMul_inverse_pair_left B m za)

theorem corrected_inverse (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (ab : Γ ⊢[PRAAx] modAt p s (matMul A B m m m) (identityMat m) m m) :
    let Z := correctedInverse p A B m m
    Γ ⊢[PRAAx] integralRect p Z m m ⋏ matEq (matMul A Z m m m) (identityMat m) m m ⋏
      matEq (matMul Z A m m m) (identityMat m) m m ⋏ modAt p s Z B m m := by
  intro Z
  have z := corrected_right_inverse hp ib (lowerAt hs ab)
  have za := right_of_equal_width (.eqRefl m) z.andE₂
  exact .andI z.andE₁ (.andI z.andE₂ (.andI za (left_inverse_modAt hp z.andE₁ za ab)))

#print axioms left_inverse_modAt
#print axioms corrected_inverse

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
