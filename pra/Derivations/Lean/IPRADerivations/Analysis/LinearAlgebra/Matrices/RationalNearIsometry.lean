import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtVector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquaredDefect
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitaryScale

/-! # A matrix close to a scaled isometry is invertible

On any nonzero vector killed by Y the discrepancy Y − c U has
squared norm ratio c². A strictly smaller Hilbert–Schmidt bound
therefore rules out a kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply natCode_nonnegative
  add_monotone)
open RationalAlgebra (multiply_commutative multiply_congr add_congr)
open RationalArgmin (rationalLE rationalEq rationalLE_congr subst_rationalLE reflexive transitive)
open RationalArithmetic (add multiply subst_multiply multiply_monotone)
open RationalBlockTriangular (matNeg)
open RationalBorderScale (border)
open RationalDivision (positive rationalEq_refl rationalEq_symm rationalEq_trans)
open RationalGramPullback (metricGram_id_basis metricGram_nonzero_factors)
open RationalLiftChainExchange (metricGram_scale_basis)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_zero_left matSub_congr_matEq
  matMul_sub_left metricGram metricGram_symmetric)
open RationalOrderLaws (rationalLE_of_rationalEq_left cancel_positive_rationalLE le_of_natCode_le)
open RationalOrthogonalBasis (vecZero subst_vecZero vecZero_matEq quadForm_pos_or_vecZero)
open RationalPositiveDefiniteEquivalence (positivePivots_metricGram_of_inj quadForm_neg
  quadForm_metricGram quadForm_congr_matEq quadForm_scaleMat)
open RationalPositiveDefiniteInverse (quadForm quadForm_congr_vec)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G U Y v m c L E : PTm n}

theorem det_nonzero_of_trivial_kernel
    (inj : Γ ⊢[PRAAx] Fm.all (vecZero (matMul (Syn.shift Y) (var 0) (Syn.shift m) (Syn.shift m) one)
      (Syn.shift m) ⟶ vecZero (var 0) (Syn.shift m))) :
    Γ ⊢[PRAAx] nonzero (determinant Y m) := by
  have sym := RationalIdentityMetric.sym (Γ := Γ) m
  have pos := positivePivots_metricGram_of_inj (identityMat m) Y m m sym
    (RationalIdentityMetric.pivots m) inj
  exact (metricGram_nonzero_factors (symmetric_positive_nonzero _ m
    (metricGram_symmetric _ Y m m sym) pos)).andE₂

theorem kernel_cost (c : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G U m)
    (z : Γ ⊢[PRAAx] vecZero (matMul Y v m m one) m)
    (pv : Γ ⊢[PRAAx] positive (quadForm G v m)) :
    Γ ⊢[PRAAx] rationalLE (multiply c c)
      (hsNormSq G G (matSub Y (scaleMat c U m m) m m) m m) := by
  let X := scaleMat c U m m
  let D := matSub Y X m m
  have image : Γ ⊢[PRAAx] matEq (matMul D v m m one) (matNeg (matMul X v m m one) m one) m one :=
    ipra_chain matEq_trans [matMul_sub_left Y X v m m one,
      matSub_congr_matEq (vecZero_matEq z) (matEq_refl _ _ _), matSub_zero_left _ _ _]
  have gram : Γ ⊢[PRAAx] matEq (metricGram G X m m) (scaleMat (multiply c c) G m m) m m :=
    matEq_trans (metricGram_scale_basis G c U m m) (scaleMat_congr_matEq (rationalEq_refl _) iso)
  have eq : Γ ⊢[PRAAx] rationalEq (quadForm G (matMul D v m m one) m)
      (multiply (multiply c c) (quadForm G v m)) :=
    ipra_chain rationalEq_trans [quadForm_congr_vec image, quadForm_neg _ _ _,
      rationalEq_symm (quadForm_metricGram G X v m m), quadForm_congr_matEq gram,
      quadForm_scaleMat _ _ _ _]
  have bound := rationalLE_of_rationalEq_left eq (quadForm_le_hsNormSq G G D v m m sg pg sg pg)
  exact cancel_positive_rationalLE pv
    (rationalLE_congr (multiply_commutative _ _) (multiply_commutative _ _) bound)

theorem nonzero_of_hs_gap (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (iso : Γ ⊢[PRAAx] isMetricIsometry G U m)
    (gap : Γ ⊢[PRAAx] neg (rationalLE (multiply c c)
      (hsNormSq G G (matSub Y (scaleMat c U m m) m m) m m))) :
    Γ ⊢[PRAAx] nonzero (determinant Y m) := by
  apply det_nonzero_of_trivial_kernel
  ipra_enter [z] with [sg,pg,iso,gap] using [subst_symmetric,subst_positivePivots,
    subst_isMetricIsometry,subst_rationalLE,subst_multiply,subst_hsNormSq,subst_matSub,
    subst_scaleMat,subst_vecZero,subst_matMul]
  ipra_scope v sh _
  refine .orE (quadForm_pos_or_vecZero (sh G) v (sh m) sg pg) .hyp0 ?_
  exact .botE _ (gap.wk.impE (kernel_cost (sh c) sg.wk pg.wk iso.wk z.wk Prf.hyp0))

theorem hsNormSq_via_scaled_unitary (Y c : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G U m) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G G Y m m)
      (multiply (natCode two) (add (multiply (multiply c c) (natCode m))
        (hsNormSq G G (matSub Y (scaleMat c U m m) m m) m m))) :=
  rationalLE_congr (.eqRefl _) (multiply_congr (.eqRefl _)
    (add_congr (hsNormSq_scaled_unitary_eq c sg pg iso) (.eqRefl _)))
    (hsNormSq_via_defect (scaleMat c U m m) Y sg pg sg pg)

theorem near_scalar (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (err : Γ ⊢[PRAAx] rationalLE (hsNormSq G G (matSub Y (border L m) m m) m m) (natCode E))
    (gap : Γ ⊢[PRAAx] lt E (L*L)) :
    Γ ⊢[PRAAx] nonzero (determinant Y m) ⋏
      rationalLE (hsNormSq G G Y m m) (natCode (two*(L*L*m+E))) := by
  have iso : Γ ⊢[PRAAx] isMetricIsometry G (identityMat m) m := metricGram_id_basis G m
  refine .andI (nonzero_of_hs_gap (c := natCode L) sg pg iso ?_) ?_
  · ipra_enter [bad] with [err,gap]
    exact le_lt_absurd _ (le_of_natCode_le (rationalLE_congr (natCode_multiply L L) (.eqRefl _)
      (transitive bad err))) gap
  refine transitive (hsNormSq_via_scaled_unitary Y (natCode L) sg pg iso) ?_
  have scale := (multiply_congr (natCode_multiply (Γ := Γ) L L) (.eqRefl (natCode m))).eqTrans
    (natCode_multiply _ _)
  have cap := add_monotone _ _ _ _ (rationalLE_congr scale.eqSymm (.eqRefl _) (reflexive _)) err
  exact rationalLE_congr (.eqRefl _) ((multiply_congr (.eqRefl _) (natCode_add _ _)).eqTrans
    (natCode_multiply _ _)) (multiply_monotone _ _ _ (natCode_nonnegative two) cap)

#print axioms det_nonzero_of_trivial_kernel
#print axioms kernel_cost
#print axioms nonzero_of_hs_gap
#print axioms hsNormSq_via_scaled_unitary
#print axioms near_scalar

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
