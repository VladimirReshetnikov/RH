import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMonicTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKrylovRelation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTranslation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowerReduction

/-! # From the first block relation to a monic annihilator

A relation of degree d gives a new monic operator killing the seed.
Its degree is positive for a nonzero seed, and cannot exceed d.
At degree one the operator is a scalar translate. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20500

namespace LeanProofs.IPRA.Analysis.RationalBlockKrylov

open_ipra


open RationalBlockAlgebraDeterminant
open RationalBlockSchur (blk)
open RationalBlockTriangular (zeroMat matAdd_congr_matEq matAdd_zero_left)
open RationalCharacteristicVariation (blockTranslate blockShift)
open RationalCyclicAction (power power_zero power_succ power_of_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a T V C m h d : PTm n}

theorem monic_one (T C m h : PTm n) :
    Γ ⊢[PRAAx] matEq (monic T C m h one)
      (blockTranslate T (blk C zero zero h) m h) (m*h) (m*h) := by
  let b := m*h
  have lead : Γ ⊢[PRAAx] matEq (power T b one) T b b := by
    ipra_rw [power_succ,power_zero] using [subst_matEq,subst_matMul]
    exact matMul_id_right _ _ _
  have value : Γ ⊢[PRAAx] matEq (matMul (power T b zero) (blockShift (blk C zero zero h) m h)
      b b b) (blockShift (blk C zero zero h) m h) b b := by
    ipra_rw [power_zero] using [subst_matEq,subst_matMul]
    exact matMul_id_left _ _ _
  exact matAdd_congr_matEq lead (ipra_chain matEq_trans [lower_succ T C m h zero,
    matAdd_congr_matEq (lower_zero T C m h) value,matAdd_zero_left _ _ _])

theorem monic_one_power (T C m h j : PTm n) :
    Γ ⊢[PRAAx] matEq (power (monic T C m h one) (m*h) j)
      (power (blockTranslate T (blk C zero zero h) m h) (m*h) j) (m*h) (m*h) :=
  power_of_matEq j (monic_one T C m h)

theorem monic_cap (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (kill : Γ ⊢[PRAAx] matEq (matMul (monic T C m h d) V (m*h) (m*h) h)
      (zeroMat (m*h) h) (m*h) h) :
    Γ ⊢[PRAAx] le (size T V m h (succ d)) d :=
  relation_cap hh field ht hv
    (matEq_trans (matEq_symm (monic_action T (isRatField_comm field) hc hv)) kill)

theorem annihilator (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V)
    (live : Γ ⊢[PRAAx] neg (matEq V (zeroMat (m*h) h) (m*h) h))
    (cap : Γ ⊢[PRAAx] le (size T V m h (succ d)) d) :
    let s := degree T V m h d
    let B := coeff T V m h s
    Γ ⊢[PRAAx] le one s ⋏ le s d ⋏ isBlockAlgMat E a s one h B ⋏
      matEq (matMul (monic T B m h s) V (m*h) (m*h) h) (zeroMat (m*h) h) (m*h) h := by
  intro s B
  have rel := degree_relation hh field ht hv cap
  have mem := coeff_block s field ht hv
  exact .andI (relation_pos rel live) (.andI (degree_spec hh field ht hv cap).andE₁
    (.andI mem (matEq_trans (monic_action T (isRatField_comm field) mem hv) rel)))

#print axioms monic_one
#print axioms monic_one_power
#print axioms monic_cap
#print axioms annihilator

end LeanProofs.IPRA.Analysis.RationalBlockKrylov
