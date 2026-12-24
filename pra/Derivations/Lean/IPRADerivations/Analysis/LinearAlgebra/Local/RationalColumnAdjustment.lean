import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFactorialAdjustment
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldIndexReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRegularInterpolation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueColumn

/-! # Adjusting an algebra element and storing a congruent column

Interpolation toward the unit clears the small primes of the complementary
norm factor. Rounding modulo the square of a nontrivial index preserves
the index and leaves a word in the fixed radix C². -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialPowerSelector (selector subst_selector)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open Products (fact)
open RationalAbsoluteProduct (abs_congr)
open RationalBorderScale (border_abs)
open RationalDeterminantTransfer (absolute_weight)
open RationalDigitColumns (column)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalIntegralBlocks (integerRect integerBasis integer_regular)
open RationalLocalInversion (scaleMat_one)
open RationalMatrixAlgebra (identityMat matEq_symm matEq_trans determinant_congr_matEq)
open RationalOrthogonalBasis (natCode_inj)
open RationalRegularInterpolation (interpolate subst_interpolate reg_interpolate reg_shift)
open RationalResidueColumn (code)
open RationalStarAlgebraTraceForm (isRatAlg isRatAlg_leftUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m X t C : PTm n}

def adjust (e m X t C : PTm n) := interpolate e m X (selector t C)

ipra_subst adjust [subst_interpolate,subst_selector]

theorem norm_unit (alg : Γ ⊢[PRAAx] isRatAlg E e m) (base : Γ ⊢[PRAAx] integerBasis E m)
    (ie : Γ ⊢[PRAAx] integerRect e m one) : Γ ⊢[PRAAx] norm E m e ≐ one := by
  have id := matEq_trans (isRatAlg_leftUnit alg) (matEq_symm (scaleMat_one (identityMat m) m m))
  have abs := abs_congr (determinant_congr_matEq _ _ m id)
  have val := absolute_weight (integer_regular base ie)
  exact (natCode_inj (rationalEq_trans (rationalEq_symm val)
    (rationalEq_trans abs (border_abs one m)))).eqTrans (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base m)

theorem adjusted (alg : Γ ⊢[PRAAx] isRatAlg E e m) (base : Γ ⊢[PRAAx] integerBasis E m)
    (ie : Γ ⊢[PRAAx] integerRect e m one) (ix : Γ ⊢[PRAAx] integerRect X m one)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] le two C)
    (g : Γ ⊢[PRAAx] good t (norm E m X)) :
    let Y := adjust e m X t C
    Γ ⊢[PRAAx] integerRect Y m one ⋏ good t (norm E m Y) ⋏
      gcd (quo (norm E m Y) t) (fact C) ≐ one := by
  intro Y
  have iy := RationalRegularInterpolation.integer (selector t C) ie ix
  exact .andI iy (RationalScalarInterpolation.selected (integer_regular base ix)
    (integer_regular base iy) hm hC g (reg_interpolate X _ alg))

theorem rounded (base : Γ ⊢[PRAAx] integerBasis E m)
    (ix : Γ ⊢[PRAAx] integerRect X m one) (hm : Γ ⊢[PRAAx] le one m)
    (ht : Γ ⊢[PRAAx] le two t) (bound : Γ ⊢[PRAAx] le t C)
    (g : Γ ⊢[PRAAx] good t (norm E m X)) :
    let w := code X m (t*t) (C*C)
    Γ ⊢[PRAAx] lt w (pw (C*C) m) ⋏ good t (norm E m (column m (C*C) w)) := by
  intro w
  have h := RationalResidueColumn.round ix (Common.one_le_mul t t g.andE₁ g.andE₁)
    (Common.mul_le_mul bound bound)
  have iy := RationalDigitColumns.integer (Γ := Γ) m (C*C) w
  exact .andI h.andE₁ (RationalSquarePerturbation.retain (integer_regular base ix)
    (integer_regular base iy) (integer_regular base h.andE₂.andE₁) hm ht g.andE₂.andE₁
    g.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂ (reg_shift E h.andE₂.andE₂))

#print axioms norm_unit
#print axioms adjusted
#print axioms rounded

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
