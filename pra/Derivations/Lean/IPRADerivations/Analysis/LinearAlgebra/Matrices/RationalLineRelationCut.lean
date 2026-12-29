import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScaledProjectedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedCutDeterminant

/-! # Cut-determinant comparison from an adjoint line relation

Suppose `Tp` and `Tm` are `G`-adjoints satisfying `Tp Tm = d (I + c e)` with
`d, c > 0` and `e` idempotent, and `A` is `G`-self-adjoint commuting with `Tp`.
For `G`-orthogonal idempotent marks `P, Q` commuting with `A` and `Tp`, this
module derives `cutComparison` for `Tp` and `d⁻¹ Tm` from `mixedTests` on the
raising operator `Tp` alone — eliminating the separate commutation and
lowering-operator trace-test hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalArgmin (rationalEq)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalCyclicAction (commutes commute_scale flip restricted)
open RationalDivision (divide subst_divide positive positive_nonzero multiply_divide_cancel
  rationalEq_of_eq rationalEq_recode rationalEq_refl rationalEq_trans)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIndependentColumns (idempotent imageOperator selectedRank)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_one scaleMat_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matTrace matMul_sub_left)
open RationalMetricTraceInequalities (isAdjointPair isAdjointPair_flip isAdjointPair_mul
  commutes_of_adjointPair selfAdjoint subst_selfAdjoint selfAdjoint_congr_matEq selfAdjoint_id
  selfAdjoint_scale selfAdjoint_sub)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A Tp Tm e d c P Q m N V W L R U B k r : PTm n}

/-- Scaled lowering operator `d⁻¹ Tm`. -/
def scaledLower (d Tm m : PTm n) : PTm n :=
  scaleMat (divide scalarOne d) Tm m m

ipra_subst scaledLower [subst_scaleMat, subst_divide, subst_scalarOne]

/-- Line relation `Tp Tm = d (I + c e)` with `Tp, Tm` forming a `G`-adjoint pair. -/
def lineSystem (G A Tp Tm e d c m : PTm n) : Fm PTm n :=
  symmetric G m ⋏ positivePivots G m ⋏ selfAdjoint G A m ⋏ isAdjointPair G Tp Tm m ⋏
  commutes Tp A m ⋏ positive d ⋏ positive c ⋏ idempotent e m ⋏
  matEq (matMul Tp Tm m m m)
    (scaleMat d (matAdd (identityMat m) (scaleMat c e m m) m m) m m) m m

/-- A `G`-orthogonal idempotent mark commuting with `A` and the raising operator `Tp`. -/
def lineMark (G A Tp P m : PTm n) : Fm PTm n :=
  idempotent P m ⋏ selfAdjoint G P m ⋏ commutes P A m ⋏ commutes P Tp m

ipra_subst lineSystem [RationalSymmetricFactorization.subst_symmetric,
  RationalSymmetricFactorization.subst_positivePivots,
  subst_selfAdjoint,
  RationalMetricTraceInequalities.subst_isAdjointPair,
  RationalCyclicAction.subst_commutes, RationalDivision.subst_positive,
  RationalIndependentColumns.subst_idempotent, subst_matEq, subst_matMul,
  RationalBlockTriangular.subst_matAdd, subst_identityMat, subst_scaleMat]

ipra_subst lineMark [RationalIndependentColumns.subst_idempotent,
  subst_selfAdjoint,
  RationalCyclicAction.subst_commutes]

theorem lineSystem_cutSystem (sys : Γ ⊢[PRAAx] lineSystem G A Tp Tm e d c m) :
    Γ ⊢[PRAAx] cutSystem G A Tp (scaledLower d Tm m) e c m := by
  ipra_obtain ⟨gs, gp, ha, hadj, ta, hd, hc, he, rs⟩ := sys
  have nzG := symmetric_positive_nonzero G m gs gp
  have nzD := positive_nonzero hd
  have sa : Γ ⊢[PRAAx] commutes (scaledLower d Tm m) A m :=
    flip (commute_scale _ (flip (commutes_of_adjointPair nzG ha hadj ta)))
  have invD : Γ ⊢[PRAAx] rationalEq (RationalArithmetic.multiply (divide scalarOne d) d) scalarOne :=
    rationalEq_trans (rationalEq_of_eq (multiply_divide_cancel scalarOne d nzD))
      (rationalEq_recode scalarOne)
  have shift : Γ ⊢[PRAAx] matEq (matMul Tp (scaledLower d Tm m) m m m)
      (matAdd (identityMat m) (scaleMat c e m m) m m) m m :=
    ipra_chain matEq_trans
      [scaleMat_mul_left (divide scalarOne d) Tp Tm m m m,
       scaleMat_congr_matEq (rationalEq_refl _) rs,
       scaleMat_scaleMat (divide scalarOne d) d _ m m,
       scaleMat_congr_matEq invD (matEq_refl _ m m),
       scaleMat_one _ m m]
  exact .andI gs (.andI gp (.andI ha (.andI ta (.andI sa (.andI hc (.andI he shift))))))

theorem lineMark_cutMark (sys : Γ ⊢[PRAAx] lineSystem G A Tp Tm e d c m)
    (pm : Γ ⊢[PRAAx] lineMark G A Tp P m) :
    Γ ⊢[PRAAx] cutMark A Tp (scaledLower d Tm m) P m := by
  ipra_obtain ⟨gs, gp, _, hadj, _, _, _, _, _⟩ := sys
  ipra_obtain ⟨hp, hPsa, pa, pt⟩ := pm
  have nzG := symmetric_positive_nonzero G m gs gp
  have ps : Γ ⊢[PRAAx] commutes P (scaledLower d Tm m) m :=
    commute_scale _ (flip (commutes_of_adjointPair nzG hPsa hadj (flip pt)))
  exact .andI hp (.andI pa (.andI pt ps))

theorem lineSystem_mean_selfAdjoint (sys : Γ ⊢[PRAAx] lineSystem G A Tp Tm e d c m) :
    Γ ⊢[PRAAx] selfAdjoint G e m := by
  ipra_obtain ⟨gs, _, _, hadj, _, hd, hc, _, rs⟩ := sys
  have prodSA : Γ ⊢[PRAAx] selfAdjoint G (matMul Tp Tm m m m) m :=
    isAdjointPair_mul hadj (isAdjointPair_flip gs hadj)
  have invD := rationalEq_trans (rationalEq_of_eq (multiply_divide_cancel scalarOne d (positive_nonzero hd)))
    (rationalEq_recode scalarOne)
  have invC := rationalEq_trans (rationalEq_of_eq (multiply_divide_cancel scalarOne c (positive_nonzero hc)))
    (rationalEq_recode scalarOne)
  have step1 : Γ ⊢[PRAAx] matEq (scaleMat (divide scalarOne d) (matMul Tp Tm m m m) m m)
      (matAdd (identityMat m) (scaleMat c e m m) m m) m m :=
    ipra_chain matEq_trans
      [scaleMat_congr_matEq (rationalEq_refl _) rs,
       scaleMat_scaleMat (divide scalarOne d) d _ m m,
       scaleMat_congr_matEq invD (matEq_refl _ m m),
       scaleMat_one _ m m]
  let subM := matSub (scaleMat (divide scalarOne d) (matMul Tp Tm m m m) m m) (identityMat m) m m
  have cancelI : Γ ⊢[PRAAx] matEq
      (matSub (matAdd (identityMat m) (scaleMat c e m m) m m) (identityMat m) m m)
      (scaleMat c e m m) m m := by
    ipra_mat_expr
  have step2 : Γ ⊢[PRAAx] matEq subM (scaleMat c e m m) m m :=
    matEq_trans (matSub_congr_matEq step1 (matEq_refl _ m m)) cancelI
  have eqE : Γ ⊢[PRAAx] matEq (scaleMat (divide scalarOne c) subM m m) e m m :=
    ipra_chain matEq_trans
      [scaleMat_congr_matEq (rationalEq_refl _) step2,
       scaleMat_scaleMat (divide scalarOne c) c e m m,
       scaleMat_congr_matEq invC (matEq_refl _ m m),
       scaleMat_one _ m m]
  exact selfAdjoint_congr_matEq eqE
    (selfAdjoint_scale (selfAdjoint_sub (selfAdjoint_scale prodSA) (selfAdjoint_id G m)))

theorem cutComparison_of_raising
    (sys : Γ ⊢[PRAAx] lineSystem G A Tp Tm e d c m)
    (p : Γ ⊢[PRAAx] lineMark G A Tp P m) (q : Γ ⊢[PRAAx] lineMark G A Tp Q m)
    (b : Γ ⊢[PRAAx] le (cutDepth A m) N)
    (t : Γ ⊢[PRAAx] mixedTests A Tp P Q m N (m*m)) :
    Γ ⊢[PRAAx] cutComparison G A Tp (scaledLower d Tm m) e c P Q m N := by
  have cs := lineSystem_cutSystem sys
  have cp := lineMark_cutMark sys p
  have cq := lineMark_cutMark sys q
  ipra_obtain ⟨gs, gp, ha, hadj, _, _, _, _, _⟩ := sys
  ipra_obtain ⟨_, hPsa, pa, _⟩ := p
  ipra_obtain ⟨_, hQsa, qa, _⟩ := q
  have nzG := symmetric_positive_nonzero G m gs gp
  have s := mixedTests_scaleMat (divide scalarOne d)
    (mixedTests_of_adjointPair nzG ha hPsa hQsa pa qa hadj t)
  exact .andI cs (.andI cp (.andI cq (.andI b (.andI t s))))

theorem line_moment_mean_of_raising (i : PTm n)
    (sys : Γ ⊢[PRAAx] lineSystem G A Tp Tm e d c m)
    (p : Γ ⊢[PRAAx] lineMark G A Tp P m) (q : Γ ⊢[PRAAx] lineMark G A Tp Q m)
    (b : Γ ⊢[PRAAx] le (cutDepth A m) N)
    (t : Γ ⊢[PRAAx] mixedTests A Tp P Q m N (m*m)) :
    Γ ⊢[PRAAx] moment A (matMul e P m m m) m i ≐ moment A (matMul e Q m m m) m i :=
  moment_mean_of_mixed i (cutComparison_of_raising sys p q b t)

theorem line_restricted_determinants_of_raising
    (sys : Γ ⊢[PRAAx] lineSystem G A Tp Tm e d c m)
    (p : Γ ⊢[PRAAx] lineMark G A Tp P m) (q : Γ ⊢[PRAAx] lineMark G A Tp Q m)
    (b : Γ ⊢[PRAAx] le (cutDepth A m) N)
    (t : Γ ⊢[PRAAx] mixedTests A Tp P Q m N (m*m))
    (u : Γ ⊢[PRAAx] restricted A (matMul e P m m m) V L U m k)
    (v : Γ ⊢[PRAAx] restricted A (matMul e Q m m m) W R B m r) :
    Γ ⊢[PRAAx] k ≐ r ⋏ rationalEq (determinant U k) (determinant B r) :=
  restricted_determinants_of_mixed (cutComparison_of_raising sys p q b t) u v

theorem line_cut_determinants_of_raising
    (sys : Γ ⊢[PRAAx] lineSystem G A Tp Tm e d c m)
    (p : Γ ⊢[PRAAx] lineMark G A Tp P m) (q : Γ ⊢[PRAAx] lineMark G A Tp Q m)
    (b : Γ ⊢[PRAAx] le (cutDepth A m) N)
    (t : Γ ⊢[PRAAx] mixedTests A Tp P Q m N (m*m)) :
    let X := matMul e P m m m
    let Y := matMul e Q m m m
    let k := selectedRank G X m m
    let r := selectedRank G Y m m
    Γ ⊢[PRAAx] k ≐ r ⋏ rationalEq (determinant (imageOperator G X A m) k)
      (determinant (imageOperator G Y A m) r) :=
  cut_determinants_of_mixed (cutComparison_of_raising sys p q b t)

theorem line_cut_determinants_of_raising_default
    (sys : Γ ⊢[PRAAx] lineSystem G A Tp Tm e d c m)
    (p : Γ ⊢[PRAAx] lineMark G A Tp P m) (q : Γ ⊢[PRAAx] lineMark G A Tp Q m)
    (t : Γ ⊢[PRAAx] mixedTests A Tp P Q m (succ (((m*m)*(m*m))*two)) (m*m)) :
    let X := matMul e P m m m
    let Y := matMul e Q m m m
    let k := selectedRank G X m m
    let r := selectedRank G Y m m
    Γ ⊢[PRAAx] k ≐ r ⋏ rationalEq (determinant (imageOperator G X A m) k)
      (determinant (imageOperator G Y A m) r) :=
  line_cut_determinants_of_raising sys p q (cutDepth_le A m) t

#print axioms lineSystem_cutSystem
#print axioms lineMark_cutMark
#print axioms lineSystem_mean_selfAdjoint
#print axioms cutComparison_of_raising
#print axioms line_moment_mean_of_raising
#print axioms line_restricted_determinants_of_raising
#print axioms line_cut_determinants_of_raising
#print axioms line_cut_determinants_of_raising_default

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
