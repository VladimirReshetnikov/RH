import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFullPivot
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredReadout
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Uniform bounds from a fixed left inverse of the measurement

A single rational left inverse of R controls the inverse of every
local frame for R. It controls each independent prefix as well at
primes where the measured prefix is integral. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (rationalEq_refl)
open RationalFullRankSolver (fullColumns full_of_left_inverse leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq wellFormedRect_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixValuation (optimalScale integral_optimalScale optimalScale_value prefix_minimal)
open RationalPrimeValuation (value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p b J R L m A k r N y : PTm n}

namespace RationalMatrixValuation

theorem measured_prefix (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (cost : Γ ⊢[PRAAx] integralRect p (scaleMat b J m L) m L)
    (src : Γ ⊢[PRAAx] integralRect p (matMul R A L m k) L k) :
    Γ ⊢[PRAAx] integralRect p (scaleMat b A m k) m k := by
  have e := matEq_trans (matEq_symm (matMul_id_left A m k))
    (matEq_trans (matMul_congr_left A m m k (matEq_symm inv)) (matMul_assoc _ _ _ _ _ _ _))
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl b) e)
      (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)))
    (integralRect_matMul _ _ _ _ _ _ hp cost src)

theorem measured_prefix_le (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (hk : Γ ⊢[PRAAx] le one k) (hr : Γ ⊢[PRAAx] le k r)
    (h : Γ ⊢[PRAAx] fullColumns A m r)
    (src : Γ ⊢[PRAAx] integralRect p (matMul R A L m k) L k) :
    Γ ⊢[PRAAx] zle (value p (optimalScale p A m k)) (value p (optimalScale p J m L)) :=
  prefix_minimal hp hk hr h (optimalScale_value _ _ _ hp).andE₁
    (measured_prefix hp inv (integral_optimalScale _ _ _ hp) src)

end RationalMatrixValuation

namespace RationalLocalClearing.Readout

variable {a : Readout n} {U : PTm 2}

theorem measured_inverse_integral (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] a.checks U p R L m N y) :
    Γ ⊢[PRAAx] integralRect p (matMul R (leftInverse a.F m m) L m m) L m := by
  unfold checks at h
  ipra_rcases h as ⟨full,_,forward,_,hi,_⟩
  have e := right_of_equal_width (.eqRefl _) (left_inverse _ _ _ full)
  have eq := matEq_trans (matMul_congr_left (leftInverse a.F m m) L m m forward)
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right a.forward L m m e) (matMul_id_right _ _ _)))
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) eq hi

theorem inverse_le (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] a.checks U p R L m N y)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m) :
    Γ ⊢[PRAAx] zle (value p (optimalScale p (leftInverse a.F m m) m m))
      (value p (optimalScale p J m L)) := by
  have rank := full_of_left_inverse (right_of_equal_width (.eqRefl _) (left_inverse _ _ _ h.andE₁))
  exact RationalMatrixValuation.measured_prefix_le hp inv hm (le_refl m) rank
    (measured_inverse_integral hp h)

#print axioms RationalMatrixValuation.measured_prefix_le
#print axioms measured_inverse_integral
#print axioms inverse_le

end RationalLocalClearing.Readout

end LeanProofs.IPRA.Analysis
