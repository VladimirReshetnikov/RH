import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKrylovRelation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace

/-! # Removing the cyclic subspace of the first relation

The scan retraction gives an algebra-linear projector R with field
rank equal to the degree of the first relation. Its image is invariant
under T and lies in any subspace containing V and the image of T. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalBlockKrylov

open_ipra


open RationalBlockAlgebraDeterminant
open RationalBlockRank (count invariant fixes_all count_of_factor)
open RationalIndependentColumns (idempotent fixes_equal fixes_right_mul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a T V m h d Q : PTm n}

theorem projection_data (s : PTm n) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V) :
    let b := m*h
    let R := projection T V m h s
    let X := orbit T V b h s
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h R ⋏ idempotent R b ⋏
      matEq (matMul R X b b (s*h)) X b (s*h) := by
  have alg := (isRatField_comm field).andE₁
  have mem := orbit_block s alg ht hv
  have data := invariant field mem (le_refl s)
  exact .andI (isBlockAlgMat_matMul alg mem data.andE₁)
    (.andI data.andE₂.andE₂.andE₁ (fixes_all data.andE₂.andE₁))

theorem projection_count (s : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V) :
    Γ ⊢[PRAAx] count (projection T V m h s) m m h ≐ size T V m h s := by
  have mem := orbit_block s (isRatField_comm field).andE₁ ht hv
  have data := projection_data s field ht hv
  exact le_antisymm (count_of_factor (C := sectionOf T V m h s) hh field mem data.andE₁
    (matEq_refl _ _ _)) (count_of_factor hh field data.andE₁ mem data.andE₂.andE₂)

theorem projection_stable (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V)
    (cap : Γ ⊢[PRAAx] le (size T V m h (succ d)) d) :
    let b := m*h
    let s := degree T V m h d
    let R := projection T V m h s
    Γ ⊢[PRAAx] matEq (matMul R (matMul T R b b b) b b b) (matMul T R b b b) b b := by
  intro b s R
  have fix := fixes_shift (projection_fixes hh field ht hv cap)
  exact fixes_equal (matMul_assoc T (orbit T V b h s) (sectionOf T V m h s) b b (s*h) b)
    (fixes_right_mul _ b fix)

theorem projection_inclusion (s : PTm n)
    (fix : Γ ⊢[PRAAx] matEq (matMul Q T (m*h) (m*h) (m*h)) T (m*h) (m*h))
    (seed : Γ ⊢[PRAAx] matEq (matMul Q V (m*h) (m*h) h) V (m*h) h) :
    let b := m*h
    let R := projection T V m h s
    Γ ⊢[PRAAx] matEq (matMul Q R b b b) R b b :=
  fixes_right_mul (sectionOf T V m h s) (m*h) (fixes_orbit_of_fixed s fix seed)

#print axioms projection_data
#print axioms projection_count
#print axioms projection_stable
#print axioms projection_inclusion

end LeanProofs.IPRA.Analysis.RationalBlockKrylov
