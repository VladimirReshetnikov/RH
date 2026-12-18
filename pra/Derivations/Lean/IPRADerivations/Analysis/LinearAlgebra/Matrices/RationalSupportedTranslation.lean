import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalModelRestriction
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleFactors

/-! # Translated rows of a convolution supported on a fiber

The row at i is indexed by j = it. Its coefficient is c(t), so
the matrix covariance is only needed when t lies on the support.
The output index i is arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args subst_total subst_args total_pos permutation permutation_zero permutes_ranks
    factor factor_at factor_zero factor_permutation)
open GaussianRationalPermutationSum (range_at inverse_at)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_left subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted_at subst_data)
open RationalMatrixFamilies (translates corresponds supportedOn subst_supportedOn supportedOn_at
  rowBody row_at)
open RationalNaturalScaling (scale_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f U s N i t x e w u z a : PTm n} {X E tag c : PTm 2}

def fiberCovariance (X E tag : PTm 2) (U s N i x e u z a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 tag (var 0) (Syn.shift z) ≐ Syn.shift a ⟶
    matEq (inst2 X (inst2 (permutation false) (var 0) (pairT (Syn.shift i) (Syn.shift u))) (Syn.shift x))
      (matMul (Syn.shift U) (inst2 E (var 0) (Syn.shift e)) (Syn.shift s) (Syn.shift s) (Syn.shift s))
      (Syn.shift s) (Syn.shift s))

ipra_subst fiberCovariance [Syn.shift_subst,Syn.subst_shift]

theorem fiberCovariance_at (cov : Γ ⊢[PRAAx] fiberCovariance X E tag U s N i x e u z a)
    (ht : Γ ⊢[PRAAx] lt t N) (hit : Γ ⊢[PRAAx] inst2 tag t z ≐ a) :
    Γ ⊢[PRAAx] matEq (inst2 X (inst2 (permutation false) t (pairT i u)) x)
      (matMul U (inst2 E t e) s s s) s s := by
  ipra_elim cov at t with [ht,hit] using [fiberCovariance,subst_matEq,subst_inst2,subst_matMul]

theorem kernel_translated (c : PTm 2) (w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (ht : Γ ⊢[PRAAx] lt t (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    let j := inst2 (permutation false) t (pairT i u)
    Γ ⊢[PRAAx] inst2 rowBody j (pairT (centralKernel c N u w) i) ≐ inst2 c t w := by
  have h := permutes_ranks hq hp hi
  exact (RationalMatrixFamilies.row_at _ _ _).eqTrans ((centralKernel_at c _ _ hi (range_at _ _ _ _ h.andE₁ ht)).eqTrans
    (congrInst2 _ (inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₁ ht) (.eqRefl _)))

theorem translates_of_fiber (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (support : Γ ⊢[PRAAx] supportedOn c tag (total q p d f) w z a)
    (cov : Γ ⊢[PRAAx] fiberCovariance X E tag U s (total q p d f) i x e (args q p d f) z a) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] translates X E c (permutation false) (centralKernel c N u w) U s N i x e w u := by
  dsimp only [translates,corresponds]
  ipra_enter [ht] with [hq,hp,hi,support,cov] using [subst_total,subst_args,subst_matEq,subst_inst2,
    subst_matMul,subst_centralKernel,subst_data,subst_supportedOn,subst_fiberCovariance]
  ipra_scope t sh _ shifting [z,a]
  refine matEq_trans (matEq_of_eq (weighted_at rowBody X _ _ _ _)) ?_
  refine matEq_trans ?_ (matMul_congr_right _ _ _ _ (matEq_of_eq (weighted_at c E _ _ _ _).eqSymm))
  refine matEq_trans (scaleMat_congr_matEq
    (RationalDivision.rationalEq_of_eq (kernel_translated c _ hq hp hi ht)) (matEq_refl _ _ _)) ?_
  refine matEq_trans ?_ (matEq_symm (scaleMat_mul_left _ _ _ _ _ _))
  ipra_cases eq_or_ne (inst2 tag t z') a' as [hit,miss] with [cov,support,ht]
  · exact scaleMat_congr_matEq (rationalEq_refl _) (fiberCovariance_at cov ht hit)
  have e := supportedOn_at support ht miss
  refine matEq_trans (scaleMat_congr_matEq e (matEq_refl _ _ _)) ?_
  refine matEq_trans (scale_zero _ _ _) (matEq_symm ?_)
  exact matEq_trans (scaleMat_congr_matEq e (matEq_refl _ _ _)) (scale_zero _ _ _)

theorem factor_fixed (side : Bool)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (ht : Γ ⊢[PRAAx] lt t (total q p d f))
    (hit : Γ ⊢[PRAAx] inst2 (factor side) t (args q p d f) ≐ zero) :
    let u := args q p d f
    Γ ⊢[PRAAx] inst2 (factor side) (inst2 (permutation false) t (pairT i u)) u ≐
      inst2 (factor side) i u := by
  have hz := total_pos d f hq hp
  have ht0 := (factor_at side q p d f t).eqSymm.eqTrans
    (hit.eqTrans (factor_zero side d f hq hp).eqSymm)
  refine (factor_at _ _ _ _ _ _).eqTrans ((factor_permutation side false hq hp hi ht).eqTrans ?_)
  refine (congrInst2 _ ht0 (.eqRefl _)).eqTrans (Prf.eqTrans
    (factor_permutation side false hq hp hi hz).eqSymm ?_)
  exact (factor_at side _ _ _ _ _).eqSymm.eqTrans
    (congrInst2 _ (permutation_zero hq hp hi) (.eqRefl _))

#print axioms translates_of_fiber
#print axioms factor_fixed

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
