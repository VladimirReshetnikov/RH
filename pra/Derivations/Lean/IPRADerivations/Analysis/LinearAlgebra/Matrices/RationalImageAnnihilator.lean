import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDecomposition
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel

/-! # A single left annihilator detecting membership in a column space

The complementary projection I − B B⁻ kills B. Its kernel is the
column space of B, including when B has dependent or empty columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_left matSub_self)
open RationalMetricPairing (matEq_of_matSub_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B A d w k : PTm n}

def annihilator (B d w : PTm n) :=
  matSub (identityMat d) (matMul B (inverse B d w) d w d) d d

theorem annihilator_apply (B A d w k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (annihilator B d w) A d d k)
      (matSub A (matMul B (coordinates B A d w k) d w k) d k) d k :=
  matEq_trans (matMul_sub_left _ _ _ _ _ _)
    (matSub_congr_matEq (matMul_id_left A d k) (matMul_assoc B _ A d w d k))

theorem annihilator_zero (B d w : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (annihilator B d w) B d d w) (zeroMat d w) d w :=
  matEq_trans (annihilator_apply B B d w w)
    (matEq_trans (matSub_congr_matEq (matEq_refl B d w) (inner B d w)) (matSub_self B d w))

theorem image_iff_annihilator :
    (Γ ⊢[PRAAx] inImage B A d w k) ↔
    (Γ ⊢[PRAAx] matEq (matMul (annihilator B d w) A d d k) (zeroMat d k) d k) := by
  have apply := annihilator_apply (Γ := Γ) B A d w k
  constructor
  · intro h
    exact matEq_trans apply
      (matEq_trans (matSub_congr_matEq (matEq_refl _ _ _) (matEq_symm h)) (matSub_self A d k))
  · intro h
    exact matEq_of_matSub_zero (matEq_trans (matEq_symm apply) h)

#print axioms annihilator_apply
#print axioms annihilator_zero
#print axioms image_iff_annihilator

end LeanProofs.IPRA.Analysis.RationalInnerInverse
