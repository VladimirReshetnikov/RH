import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCenteredFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitCubeTrace

/-! # Short representatives of rational columns modulo integral translation

Given an integral numerator X and a positive denominator d, reduce X
coordinatewise modulo d and then divide by d. The resulting column is an
integral translate of X/d and lies in the unit cube. Clearing all entries
first gives the same conclusion for any rational column. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalResidueColumn

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_order subst_natCode)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq rationalEq_congr rationalLE subst_rationalLE)
open RationalArithmetic (multiply)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalBorderScale (abs_natCode)
open RationalDigitColumns (column subst_column)
open RationalDivision (reciprocal subst_reciprocal rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_multiply_congr rationalEq_multiply_one_right)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (digit_lt)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq)
open RationalMatrixAlgebra (matEq matEq_at matEq_refl matEq_trans)
open RationalMatrixDenominator (clear subst_clear)
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalNaturalScaling (divide_scale)
open RationalOrderLaws (cancel_positive_rationalLE rationalLE_of_rationalEq rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteEquivalence (posSemiDef)
open RationalPositiveDefiniteInverse (quadForm quadForm_congr_vec)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalSpectralAndTraceBounds (unitCube quadForm_le_dim_trace)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H v X m d B : PTm n}

def reduced (X m d B : PTm n) :=
  scaleMat (reciprocal (natCode d)) (column m B (code X m d B)) m one

ipra_subst reduced [subst_scaleMat,subst_reciprocal,subst_natCode,subst_column,subst_code]

private theorem digit_bound {a t : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] lt a d)
    (e : Γ ⊢[PRAAx] rationalEq (multiply (natCode d) t) (natCode a)) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs t) scalarOne := by
  apply cancel_positive_rationalLE (positive_natCode_of_pos hd)
  refine rationalLE_of_rationalEq ?_ (rationalEq_symm (rationalEq_multiply_one_right _))
    (natCode_order a d (le_of_lt ha))
  exact ipra_chain rationalEq_trans [
    rationalEq_symm (abs_natCode a), abs_congr (rationalEq_symm e), abs_mul _ _,
    rationalEq_multiply_congr (abs_natCode d) (rationalEq_refl _)]

theorem reduced_cube (X : PTm n) (hd : Γ ⊢[PRAAx] le one d) (fit : Γ ⊢[PRAAx] le d B) :
    Γ ⊢[PRAAx] unitCube (reduced X m d B) m := by
  unfold unitCube
  ipra_enter [hi] with [hd,fit] using [subst_rationalLE,subst_scalarAbs,subst_cell,subst_reduced,
    subst_scalarOne]
  ipra_scope i sh Δ shifting [X,m,d,B]
  have e := RationalCenteredFrame.scale_divide (column m' B' (code X' m' d' B')) m' one hd
  have pos : Δ ⊢[PRAAx] lt zero one := le_refl one
  exact digit_bound hd (digit_lt (cell X' i zero) hd) (rationalEq_congr
    (scaleMat_at _ _ _ _ _ _ hi pos) (entry X' hd fit hi) (matEq_at e hi pos))

theorem reduced_bound (X : PTm n) (hd : Γ ⊢[PRAAx] le one d) (fit : Γ ⊢[PRAAx] le d B)
    (sym : Γ ⊢[PRAAx] symmetric H m) (psd : Γ ⊢[PRAAx] posSemiDef H m) :
    Γ ⊢[PRAAx] rationalLE (quadForm H (reduced X m d B) m) (multiply (natCode m) (matTrace H m)) :=
  quadForm_le_dim_trace sym psd (reduced_cube X hd fit)

/-- If X clears the denominator of v, the same correction as in
`round` translates v into the unit cube. -/
theorem round_scaled (ix : Γ ⊢[PRAAx] integerRect X m one)
    (hd : Γ ⊢[PRAAx] le one d) (fit : Γ ⊢[PRAAx] le d B)
    (clear : Γ ⊢[PRAAx] matEq X (scaleMat (natCode d) v m one) m one) :
    let Z := correction X m d B
    Γ ⊢[PRAAx] integerRect Z m one ⋏ matEq (reduced X m d B) (matAdd v Z m one) m one := by
  intro Z
  have r := (round ix hd fit).andE₂
  have e := matEq_trans r.andE₂ (matAdd_congr_matEq clear (matEq_refl _ _ _))
  refine .andI r.andE₁ (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) e) ?_)
  exact matEq_trans (scaleMat_add _ _ _ _ _)
    (matAdd_congr_matEq (divide_scale d v m one hd) (divide_scale d Z m one hd))

/-- A computable integral shift, independent of the choice of quadratic form. -/
def integralShift (v m : PTm n) :=
  let d := clear v m one
  correction (scaleMat (natCode d) v m one) m d d

ipra_subst integralShift [subst_correction,subst_scaleMat,subst_natCode,subst_clear]

theorem short_translate (v : PTm n) (sym : Γ ⊢[PRAAx] symmetric H m)
    (psd : Γ ⊢[PRAAx] posSemiDef H m) :
    let Z := integralShift v m
    Γ ⊢[PRAAx] integerRect Z m one ⋏
      rationalLE (quadForm H (matAdd v Z m one) m) (multiply (natCode m) (matTrace H m)) := by
  intro Z
  let d := clear v m one
  let X := scaleMat (natCode d) v m one
  have hd := RationalMatrixDenominator.positive (Γ := Γ) v m one
  have r := round_scaled (RationalMatrixDenominator.integer v m one) hd (le_refl d)
    (matEq_refl X m one)
  exact .andI r.andE₁ (rationalLE_of_rationalEq_left (quadForm_congr_vec r.andE₂)
    (reduced_bound X hd (le_refl d) sym psd))

#print axioms subst_integralShift
#print axioms short_translate
#print axioms subst_reduced
#print axioms reduced_cube
#print axioms reduced_bound
#print axioms round_scaled

end LeanProofs.IPRA.Analysis.RationalResidueColumn
