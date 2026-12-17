import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageAnnihilator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailSystem

/-! # Testing successive blocks of a flag by left annihilation

A new block of A is in the span of B and the preceding columns of A
exactly when every matrix killing those two lists kills the longer
prefix. Thus successive tests can use different earlier columns. -/

set_option autoImplicit false
set_option maxHeartbeats 770000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (subMat)
open RationalBlockTriangular (matNeg zeroMat subst_zeroMat matMul_zero_left matAdd_zero_left)
open RationalBorderedColumns (hcat_vanish recover_initial first_columns initial tailBlock)
open RationalInnerInverse (annihilator annihilator_zero image_iff_annihilator)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalLocalLattice (matMul_hcat_right)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra
open RationalMetricPairing (matEq_of_matSub_zero)
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {L A B d r j k h : PTm n}

def kills (L A d j : PTm n) := matEq (matMul L A d d j) (zeroMat d j) d j

ipra_subst kills [subst_matEq,subst_matMul,subst_zeroMat]

def test (A B d j r : PTm n) := annihilator (system A B d j r) d (r+j)

theorem test_zero (A B d j r : PTm n) :
    let L := test A B d j r
    Γ ⊢[PRAAx] kills L A d j ⋏ kills L B d r := by
  intro L
  let P := subMat A zero zero d j
  have parts := hcat_vanish (matEq_trans
    (matEq_symm (matMul_hcat_right (Γ := Γ) L B (matNeg P d j) d d r j))
    (annihilator_zero (system A B d j r) d (r+j)))
  have neg := matEq_trans (matEq_symm (matMul_neg_right L P d d j)) parts.andE₂
  have eq := matEq_of_matSub_zero (matEq_trans (matAdd_zero_left _ d j) neg)
  exact .andI (matEq_trans (matMul_congr_right L d d j (matEq_symm (matEq_subMat_zero_id A d j)))
    (matEq_symm eq)) parts.andE₁

theorem of_test (ok : Γ ⊢[PRAAx] kills (test A B d j r) A d (j+k)) :
    Γ ⊢[PRAAx] solvable A B d j k r := by
  let L := test A B d j r
  have split := matEq_trans (matMul_congr_right L d d _ (matEq_hcat_subMat (Γ := Γ) A d j k))
    (matMul_hcat_right _ _ _ _ _ _ _)
  exact image_iff_annihilator.mpr (hcat_vanish (matEq_trans (matEq_symm split) ok)).andE₂

theorem extend_kills (ok : Γ ⊢[PRAAx] solvable A B d j k r)
    (first : Γ ⊢[PRAAx] kills L A d j) (other : Γ ⊢[PRAAx] kills L B d r) :
    Γ ⊢[PRAAx] kills L A d (j+k) := by
  let U := prefixRows A B d j k r
  let V := coefficients A B d j k r
  have tail := matEq_trans (matMul_assoc L A (tailBlock U j k) d d (j+k) k)
    (matEq_trans (matMul_congr_right L d d k (solve ok))
      (matEq_trans (matEq_symm (matMul_assoc L B V d d r k))
        (matEq_trans (matMul_congr_left V _ _ _ other) (matMul_zero_left _ _ _ _))))
  have head := matEq_trans (matMul_assoc L A (initial j k) d d (j+k) j)
    (matEq_trans (matMul_congr_right _ _ _ _ (first_columns A d j k))
      (matEq_trans (matMul_congr_right _ _ _ _ (matEq_subMat_zero_id A d j)) first))
  exact matEq_trans (matEq_symm (recover_initial tail))
    (matEq_trans (matMul_congr_left _ _ _ _ head) (matMul_zero_left _ _ _ _))

theorem append (first : Γ ⊢[PRAAx] solvable A B d j k r)
    (next : Γ ⊢[PRAAx] solvable A B d (j+k) h r) :
    Γ ⊢[PRAAx] solvable A B d j (k+h) r := by
  have base := test_zero (Γ := Γ) A B d j r
  apply of_test
  ipra_rw [←add_assoc j k h] using [subst_kills]
  exact extend_kills next (extend_kills first base.andE₁ base.andE₂) base.andE₂

#print axioms test_zero
#print axioms of_test
#print axioms extend_kills
#print axioms append

end LeanProofs.IPRA.Analysis.RationalTailSystem
