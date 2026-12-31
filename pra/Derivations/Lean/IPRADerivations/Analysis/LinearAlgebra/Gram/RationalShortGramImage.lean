import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtVector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Bounding Gram images of basis columns and integral translates

Use the same Hilbert–Schmidt estimate twice, once for a rectangular
map and once for its metric adjoint. Both kinds of input column
cost at most the dimension times the trace of the source metric. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalL1 (subst_scalarAbs)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalBorderScale (abs_natCode)
open RationalDivision (rationalEq_symm)
open RationalGaussianEmbedding (subst_scalarOne)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace)
open RationalMetricTraceInequalities (hsNormSq quadForm_image_bound hs_adjoint_bound)
open RationalOrderLaws (rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteEquivalence (posSemiDef_of_positivePivots)
open RationalPositiveDefiniteInverse (quadForm quadForm_congr_vec)
open RationalResidueColumn (integralShift subst_integralShift short_translate)
open RationalSignedInteger (natCode natCode_multiply natCode_order)
open RationalSpectralAndTraceBounds (unitCube quadForm_le_dim_trace)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol stdCol_diag stdCol_off)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translated (v m : PTm n) := matAdd v (integralShift v m) m one

ipra_subst translated [subst_matAdd,subst_integralShift]

theorem unit_cube (m k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] unitCube (stdCol m k) m := by
  unfold unitCube
  ipra_enter [hi] with [hk] using [subst_scalarAbs,subst_cell,subst_stdCol,subst_scalarOne]
  ipra_scope i sh Δ shifting [m,k]
  ipra_rcases eq_or_ne i k' as e | ne with [hi,hk]
  · ipra_rw [stdCol_diag m' k' i hi hk e] using [subst_scalarAbs,RationalArgmin.subst_rationalLE]
    exact rationalLE_of_rationalEq_left (rationalEq_symm (abs_natCode one))
      (natCode_order one one (le_refl _))
  ipra_rw [stdCol_off m' k' i hi hk ne] using [subst_scalarAbs,RationalArgmin.subst_rationalLE]
  exact rationalLE_of_rationalEq_left (rationalEq_symm (abs_natCode zero))
    (natCode_order zero one (zero_le _))

theorem gram_image (G H Y v M m E w : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G M) (gp : Γ ⊢[PRAAx] positivePivots G M)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (ht : Γ ⊢[PRAAx] matTrace H m ≐ natCode w)
    (hy : Γ ⊢[PRAAx] rationalLE (hsNormSq G H Y M m) (natCode E))
    (hv : Γ ⊢[PRAAx] rationalLE (quadForm H v m) (multiply (natCode m) (matTrace H m))) :
    Γ ⊢[PRAAx] rationalLE (quadForm H (matMul (gramOp G H Y M m) v m m one) m)
      (natCode (E*(E*(m*w)))) := by
  have vcap := rationalLE_congr (.eqRefl _)
    ((multiply_congr (.eqRefl _) ht).eqTrans (natCode_multiply m w)) hv
  have ycap := quadForm_image_bound G H Y v M m E (m*w) gs gp hs hp hy vcap
  have adj := hs_adjoint_bound G H Y M m E gs gp hs hp hy
  have z := quadForm_image_bound H G _ _ m M E _ hs hp gs gp adj ycap
  exact rationalLE_of_rationalEq_left (quadForm_congr_vec (matEq_symm (matMul_assoc _ _ _ _ _ _ _))) z

theorem gram_images (H Y v m k E w : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (ht : Γ ⊢[PRAAx] matTrace H m ≐ natCode w)
    (hy : Γ ⊢[PRAAx] rationalLE (hsNormSq H H Y m m) (natCode E))
    (hk : Γ ⊢[PRAAx] lt k m) :
    let G := gramOp H H Y m m
    let cap := natCode (E*(E*(m*w)))
    Γ ⊢[PRAAx] rationalLE (quadForm H (matMul G (stdCol m k) m m one) m) cap ⋏
      rationalLE (quadForm H (matMul G (translated v m) m m one) m) cap := by
  have psd := posSemiDef_of_positivePivots H m hs hp
  exact .andI
    (gram_image H H Y _ m m E w hs hp hs hp ht hy
      (quadForm_le_dim_trace hs psd (unit_cube m k hk)))
    (gram_image H H Y _ m m E w hs hp hs hp ht hy (short_translate v hs psd).andE₂)

#print axioms unit_cube
#print axioms gram_image
#print axioms gram_images

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
