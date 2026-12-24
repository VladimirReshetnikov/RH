import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjugateColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortMultiple
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightBounds

/-! # A nonzero integral competitor with a short image

Take the whole absolute determinant as the modulus. Keep the
power estimate for the image so no root term is needed later. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open RationalColumnHeight (height le_of_entries)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLocalInversion (scaleMat_one)
open RationalMatrixAlgebra (matMul matEq_trans)
open RationalOrthogonalBasis (vecZero)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq)
open RationalShortMultiple (coefficient subst_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n}

def competitor (G d : PTm n) := coefficient G d (weight G d)

ipra_subst competitor [subst_coefficient,subst_weight]

theorem short_image (ig : Γ ⊢[PRAAx] integerMatrix G d)
    (nz : Γ ⊢[PRAAx] le one (weight G d)) (hd : Γ ⊢[PRAAx] le one d) :
    let Y := competitor G d
    let V := matMul G Y d d one
    Γ ⊢[PRAAx] integerRect Y d one ⋏ neg (vecZero Y d) ⋏ neg (vecZero V d) ⋏
      le (pw (height V d) d) (weight G d) := by
  intro Y V
  have sol := RationalShortMultiple.solution ig hd nz (le_refl one)
    (Common.mul_one_right _).eqSymm (coprime_one _)
  ipra_rcases sol as ⟨ix,live,small,root,iy,rel⟩
  have eq := matEq_trans rel (scaleMat_one _ d one)
  have nv : Γ ⊢[PRAAx] neg (vecZero V d) :=
    .impI (live.wk.impE (vecZero_congr_matEq eq.wk Prf.hyp0))
  have ny : Γ ⊢[PRAAx] neg (vecZero Y d) :=
    .impI (nv.wk.impE (image_zero G d Prf.hyp0))
  have h := le_of_entries (integer_mul ig iy) (RationalEmbeddedLength.entries_congr
    eq small)
  exact .andI iy (.andI ny (.andI nv (le_trans (pw_le_pw d h) root)))

#print axioms subst_competitor
#print axioms short_image

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
