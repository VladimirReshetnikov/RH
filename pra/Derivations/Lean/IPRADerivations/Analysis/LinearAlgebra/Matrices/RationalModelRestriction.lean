import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupedCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelConjugation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Restrict a model to the support of its coefficient

The equivariance equations use the defect only after multiplication
by the coefficient. If that coefficient is supported on one fiber,
the model can be set to zero elsewhere for the character estimate.
The error family, its bounds and the reference rows are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalLocalInversion (scaleMat_congr_matEq subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixAverages (weightedBody weighted_at data subst_data defectBody defectData
  subst_defectData defect_at)
open RationalMatrixTraceAndProjectors (matTrace_congr matTrace_zero subst_matSub)
open RationalMetricTraceInequalities (subst_isMetricIsometry)
open RationalNaturalScaling (scale_zero)
open RationalPermutationSum (subst_permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U B c tag : PTm 2} {s N j z w i : PTm n}

namespace RationalMatrixFamilies

def supportedOn (c tag : PTm 2) (N w z j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 tag (var 0) (Syn.shift z) ≐ Syn.shift j) ⟶
    rationalEq (inst2 c (var 0) (Syn.shift w)) (natCode zero))

ipra_subst supportedOn [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_inst2,
  GaussianRationalSyntheticBounds.subst_natCode]

theorem supportedOn_at (h : Γ ⊢[PRAAx] supportedOn c tag N w z j)
    (hi : Γ ⊢[PRAAx] lt i N) (miss : Γ ⊢[PRAAx] neg (inst2 tag i z ≐ j)) :
    Γ ⊢[PRAAx] rationalEq (inst2 c i w) (natCode zero) := by
  ipra_elim h at i with [hi,miss] using [supportedOn,subst_rationalEq,subst_inst2,
    GaussianRationalSyntheticBounds.subst_natCode]

theorem equivariant_of_agrees {X E F l r V L : PTm 2} {M G J x e f u v t : PTm n}
    (src : Γ ⊢[PRAAx] equivariant X E c l r V L M G s N J x e w u v t)
    (eq : Γ ⊢[PRAAx] agrees (weightedBody c E) (weightedBody c F) N (data w e s) (data w f s) s) :
    Γ ⊢[PRAAx] equivariant X F c l r V L M G s N J x f w u v t := by
  unfold equivariant
  ipra_enter [hi] with [src,eq] using [subst_equivariant,subst_agrees,subst_data,
    subst_isMetricIsometry,subst_inst2,subst_permutes,subst_translates]
  ipra_rcases equivariant_at src hi as ⟨iso,perm,t⟩
  refine .andI iso (.andI perm ?_)
  unfold translates corresponds
  ipra_enter [hk] with [t,eq] using [subst_translates,subst_agrees,subst_data,
    subst_matEq,subst_inst2,subst_matMul]
  exact matEq_trans (corresponds_at t hk) (matMul_congr_right _ _ _ _ (agrees_at eq hk))

theorem weighted_defect_kept (U B : PTm 2) (L R s m x y : PTm n)
    (h : Γ ⊢[PRAAx] supportedOn c tag N w z j) :
    Γ ⊢[PRAAx] agrees (weightedBody c (defectBody U B))
      (weightedBody c (defectBody U (kept tag B))) N
      (data w (defectData L R s m x y) s)
      (data w (defectData L R s m x (arguments j s z y)) s) s := by
  unfold agrees
  ipra_enter [hi] with [h] using [subst_supportedOn,subst_matEq,subst_inst2,subst_data,
    subst_defectData,subst_arguments]
  ipra_scope i sh _ shifting [s,z,j,y]
  ipra_rw [weighted_at c (defectBody U B) _ _ _ _,weighted_at c (defectBody U (kept tag B)) _ _ _ _]
    using [subst_matEq,subst_scaleMat]
  ipra_cases eq_or_ne (inst2 tag i z') j' as [hit,miss] with [h,hi]
  · ipra_rw [defect_at U B _ _ _ _ _ _ _,defect_at U (kept tag B) _ _ _ _ _ _ _,
      kept_hit B s' y' hit] using [subst_matEq,subst_scaleMat,subst_matSub]
    exact matEq_refl _ _ _
  have e := supportedOn_at h hi miss
  refine matEq_trans (scaleMat_congr_matEq e (matEq_refl _ _ _)) ?_
  refine matEq_trans (scale_zero _ _ _) (matEq_symm ?_)
  exact matEq_trans (scaleMat_congr_matEq e (matEq_refl _ _ _)) (scale_zero _ _ _)

end RationalMatrixFamilies

namespace RationalProjectedEnergy.ProjectionData

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total args)
open RationalMatrixFamilies (kept arguments kept_hit kept_miss supportedOn equivariant_of_agrees
  weighted_defect_kept)
open RationalGaussianEmbedding (scalarZero)

variable {G H A m b x q p d f : PTm n}

def onFiber (D : ProjectionData n) (tag : PTm 2) (z j s : PTm n) : ProjectionData n :=
  { D with model := kept tag D.model, modelArg := arguments j s z D.modelArg }

theorem character_hit (D : ProjectionData n) (s : PTm n)
    (hit : Γ ⊢[PRAAx] inst2 tag i z ≐ j) :
    let K := D.onFiber tag z j s
    Γ ⊢[PRAAx] inst2 (character K.model) i (pairT K.modelArg s) ≐
      inst2 (character D.model) i (pairT D.modelArg s) :=
  (character_at _ _ _ _).eqTrans ((matTrace_congr (kept_hit _ _ _ hit) (.eqRefl _)).eqTrans
    (character_at _ _ _ _).eqSymm)

theorem character_miss (D : ProjectionData n) (s : PTm n)
    (miss : Γ ⊢[PRAAx] neg (inst2 tag i z ≐ j)) :
    let K := D.onFiber tag z j s
    Γ ⊢[PRAAx] inst2 (character K.model) i (pairT K.modelArg s) ≐ scalarZero :=
  (character_at _ _ _ _).eqTrans ((matTrace_congr (kept_miss _ _ _ miss) (.eqRefl _)).eqTrans
    (matTrace_zero s))

theorem errorTests_onFiber (D : ProjectionData n) {u : PTm n}
    (h : Γ ⊢[PRAAx] supportedOn D.coeff tag N D.coeffArg z j)
    (src : Γ ⊢[PRAAx] D.errorTests U G H A m s b N u x) :
    Γ ⊢[PRAAx] (D.onFiber tag z j s).errorTests U G H A m s b N u x := by
  unfold errorTests at src
  ipra_rcases src as ⟨pos,bound,eq,mass⟩
  exact .andI pos (.andI bound (.andI (equivariant_of_agrees eq
    (weighted_defect_kept _ _ _ _ _ _ _ _ h)) mass))

theorem fromSeeds_modelTests_onFiber (D : ProjectionData n) (W r : PTm n) (tag : PTm 2) (z j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (support : let N := total q p d f
      let K := D.fromSeeds W r N (args q p d f)
      Γ ⊢[PRAAx] supportedOn K.coeff tag N K.coeffArg z j)
    (chars : Γ ⊢[PRAAx] (D.onFiber tag z j s).characterTest s (total q p d f) (args q p d f))
    (errors : Γ ⊢[PRAAx] (D.fromSeeds W r (total q p d f) (args q p d f)).errorTests
      U G H A m s b (total q p d f) (args q p d f) x) :
    let N := total q p d f
    let u := args q p d f
    let K := ((D.fromSeeds W r N u).onFiber tag z j s).withConjugation N u
    Γ ⊢[PRAAx] K.modelTests U G H A m s b N u x :=
  (D.onFiber tag z j s).fromSeeds_modelTests W r hq hp
    (.andI chars ((D.fromSeeds W r _ _).errorTests_onFiber support errors))

#print axioms RationalMatrixFamilies.equivariant_of_agrees
#print axioms RationalMatrixFamilies.weighted_defect_kept
#print axioms errorTests_onFiber
#print axioms fromSeeds_modelTests_onFiber

end RationalProjectedEnergy.ProjectionData

end LeanProofs.IPRA.Analysis
