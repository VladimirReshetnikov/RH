import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCayleyQuotient
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayley

/-! # Cayley transforms on a regular block space

The denominator comes with a local inverse. Uniqueness identifies
that inverse with the inverse in the block algebra. The difference
of two mutually adjoint maps then gives an exact isometry. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_id isBlockAlgMat_add
  isBlockAlgMat_sub)
open RationalCayley (adjoints side)
open RationalLocalCayley (regular transform)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matInv_unique)
open RationalMatrixTraceAndProjectors (matSub)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalStarAlgebraTraceForm (isCommRatAlg blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a H U h A V X P Q M N : PTm n}

theorem regular_unit (hp : Γ ⊢[PRAAx] prime p)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a U U h A)
    (unit : Γ ⊢[PRAAx] unimodular p A V (U*h)) :
    Γ ⊢[PRAAx] regularGL E a U h A :=
  .andI lin (unimodular_det_unit _ _ _ _ hp unit).andE₁

theorem regular_unit_inverse (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (lin : Γ ⊢[PRAAx] isBlockAlgMat E a U U h A)
    (unit : Γ ⊢[PRAAx] unimodular p A V (U*h)) :
    Γ ⊢[PRAAx] regularGL E a U h V := by
  have r := regular_unit hp lin unit
  exact regular_congr (matInv_unique _ _ _ _ (ratInv_mul_left _ _ r.andE₂)
    unit.andE₂.andE₂.andE₁) (regular_inv alg r)

theorem regular_cayley (hp : Γ ⊢[PRAAx] prime p) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a U U h X)
    (ok : Γ ⊢[PRAAx] regular p X P Q (U*h)) :
    Γ ⊢[PRAAx] regularGL E a U h (transform X Q (U*h)) := by
  have i := isBlockAlgMat_id E a U h alg.andE₁
  exact regular_mul alg.andE₁ (regular_unit hp (isBlockAlgMat_add i lin) ok.andE₂.andE₁)
    (regular_unit_inverse hp alg (isBlockAlgMat_sub i lin) ok.andE₂.andE₂)

theorem cayley_isometry (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (l : Γ ⊢[PRAAx] isBlockAlgMat E a U U h M)
    (r : Γ ⊢[PRAAx] isBlockAlgMat E a U U h N)
    (f : Γ ⊢[PRAAx] adjoints (blockMetric H U h) M N (U*h))
    (g : Γ ⊢[PRAAx] adjoints (blockMetric H U h) N M (U*h))
    (ok : Γ ⊢[PRAAx] regular p (matSub M N (U*h) (U*h)) P Q (U*h)) :
    Γ ⊢[PRAAx] isometry E a H U h (transform (matSub M N (U*h) (U*h)) Q (U*h)) := by
  let m := U*h
  have den : Γ ⊢[PRAAx] matEq (side N M m) (matSub (identityMat m) (matSub M N m m) m m) m m := by
    unfold side
    ipra_mat_expr
  have inv := matEq_trans (matEq_matMul den (matEq_refl Q m m)) ok.andE₂.andE₂.andE₂.andE₂.andE₁
  exact .andI (regular_cayley hp alg (isBlockAlgMat_sub l r) ok) (RationalCayley.isometry f g inv)

#print axioms regular_unit
#print axioms regular_unit_inverse
#print axioms regular_cayley
#print axioms cayley_isometry

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
