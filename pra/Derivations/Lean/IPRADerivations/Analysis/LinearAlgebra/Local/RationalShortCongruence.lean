import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetCollision
import IPRADerivations.Foundations.IntegerRoot

/-! # A short nonzero solution of an integral congruence system

If the congruence kernel has index at most H, the integer box of
side 1 + floor(H^(1/m)) contains two points of the same coset.
Their difference X satisfies W X = M Y for a computed integral
column Y. The exponent m counts the unknowns, independently of the
number of congruences. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalShortCongruence

open_ipra
open LeanProofs.IPRA.Foundations.IntegerRoot (root subst_root fits bounds)
open RationalCosetCollision (first second delta subst_first subst_second subst_delta collision)
open RationalDigitColumns (difference subst_difference difference_integer difference_bound
  difference_nonzero)
open RationalEmbeddedLength (entries)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalKernelProduct (generate)
open RationalLevelBasis (basis quotient subst_quotient)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matMul subst_matMul matEq matEq_trans matMul_congr_right)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W m q M H : PTm n}

def short (W m q M H : PTm n) :=
  let b := succ (root H m)
  difference m b (first W m q M H b) (second W m q M H b)

def companion (W m q M H : PTm n) :=
  matMul (quotient W m q M) (delta W m q M H (succ (root H m))) q m one

ipra_subst short [subst_difference,subst_first,subst_second,subst_root]
ipra_subst companion [subst_matMul,subst_quotient,subst_delta,subst_root]

theorem small (W m q M H : PTm n) :
    Γ ⊢[PRAAx] entries (short W m q M H) m one (root H m) :=
  difference_bound _ _ _ _

theorem integral (W m q M H : PTm n) :
    Γ ⊢[PRAAx] integerRect (short W m q M H) m one :=
  difference_integer _ _ _ _

theorem nonzero (iw : Γ ⊢[PRAAx] integerRect W q m) (hm : Γ ⊢[PRAAx] le one M)
    (pos : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] le (weight (basis W m q M) m) H) :
    Γ ⊢[PRAAx] neg (vecZero (short W m q M H) m) := by
  have pair := collision (succ (root H m)) iw hm h
  exact difference_nonzero (Common.one_le_succ _) pair.andE₁ (fits pos pair.andE₂.andE₁)

theorem equation (iw : Γ ⊢[PRAAx] integerRect W q m) (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] le (weight (basis W m q M) m) H) :
    let X := short W m q M H
    let Y := companion W m q M H
    Γ ⊢[PRAAx] integerRect Y q one ⋏ matEq (matMul W X q m one) (scaleMat (natCode M) Y q one) q one := by
  intro X Y
  have pair := (collision (succ (root H m)) iw hm h).andE₂.andE₂
  have kernel := RationalLevelBasis.spec iw hm (le_refl q)
  have sol := generate kernel.andE₁ kernel.andE₂ pair.andE₁
  exact .andI sol.andE₂.andE₁
    (matEq_trans (matMul_congr_right W q m one pair.andE₂) sol.andE₂.andE₂)

theorem solution (iw : Γ ⊢[PRAAx] integerRect W q m) (hm : Γ ⊢[PRAAx] le one M)
    (pos : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] le (weight (basis W m q M) m) H) :
    let X := short W m q M H
    let Y := companion W m q M H
    Γ ⊢[PRAAx] integerRect X m one ⋏ neg (vecZero X m) ⋏ entries X m one (root H m) ⋏
      le (pw (root H m) m) H ⋏ integerRect Y q one ⋏
      matEq (matMul W X q m one) (scaleMat (natCode M) Y q one) q one :=
  .andI (integral W m q M H) (.andI (nonzero iw hm pos h) (.andI (small W m q M H)
    (.andI (bounds H pos).andE₁ (equation iw hm h))))

#print axioms small
#print axioms integral
#print axioms nonzero
#print axioms equation
#print axioms solution

end LeanProofs.IPRA.Analysis.RationalShortCongruence
