import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExtensionTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTransportedAction

/-! # Mixed powers on a summand of the ambient space

The extension of the product is the product of the ambient powers
followed on the right by the projection onto the summand. A positive
power of a second operator supported there absorbs the projection.
The first exponent may be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra
open RationalCyclicAction (power power_succ power_intertwine)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A T X Y B L E m r : PTm n}

theorem power_right_support (j : PTm n)
    (keep : Γ ⊢[PRAAx] matEq (matMul T E m m m) T m m) :
    Γ ⊢[PRAAx] matEq (matMul (power T m (succ j)) E m m m) (power T m (succ j)) m m := by
  have swap := power_intertwine (U := T) (V := T) (T := T) (b := m) (k := m) j
    (matEq_refl (Γ := Γ) _ m m)
  ipra_rw* [power_succ] using [subst_matEq,subst_matMul]
  ipra_mat_mul [matEq_symm swap,keep]

theorem extension_product (L i j : PTm n)
    (a : Γ ⊢[PRAAx] matEq (matMul A B m m r) (matMul B X m r r) m r)
    (t : Γ ⊢[PRAAx] matEq (matMul T B m m r) (matMul B Y m r r) m r) :
    Γ ⊢[PRAAx] matEq (extension B L (matMul (power X r i) (power Y r j) r r r) m r)
      (matMul (matMul (power A m i) (power T m j) m m m) (matMul B L m r m) m m m) m m := by
  unfold extension
  ipra_mat_mul [power_intertwine j t,power_intertwine i a]

theorem extension_positive_product (i j : PTm n)
    (a : Γ ⊢[PRAAx] matEq (matMul A B m m r) (matMul B X m r r) m r)
    (t : Γ ⊢[PRAAx] matEq (matMul T B m m r) (matMul B Y m r r) m r)
    (keep : Γ ⊢[PRAAx] matEq (matMul T (matMul B L m r m) m m m) T m m) :
    Γ ⊢[PRAAx] matEq (extension B L (matMul (power X r i) (power Y r (succ j)) r r r) m r)
      (matMul (power A m i) (power T m (succ j)) m m m) m m := by
  refine matEq_trans (extension_product L i (succ j) a t) ?_
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ _ _ _ (power_right_support j keep))

theorem extension_inclusion (X : PTm n)
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (matMul (extension B L X m r) B m m r) (matMul B X m r r) m r := by
  unfold extension
  ipra_mat_mul [ret]

theorem extension_powers (X Y i j : PTm n)
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (extension B L (matMul (power X r i) (power Y r (succ j)) r r r) m r)
      (matMul (power (extension B L X m r) m i) (power (extension B L Y m r) m (succ j)) m m m) m m := by
  apply extension_positive_product i j (extension_inclusion X ret) (extension_inclusion Y ret)
  unfold extension
  ipra_mat_mul [ret]

#print axioms power_right_support
#print axioms extension_product
#print axioms extension_positive_product
#print axioms extension_inclusion
#print axioms extension_powers

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
