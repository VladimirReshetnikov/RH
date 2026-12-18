import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAmplitudeRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFilteredModels
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumSplit

/-! # The one-level bound in terms of the original amplitude rows

Only entrywise rational equality is required when replacing the
compressed matrix family by a table of amplitudes. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum_ext termwiseEq subst_term)
open RationalMatrixAlgebra
open RationalMatrixAverages (defectBody defectData subst_defectData defect_at)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq inst2_diagSumBody)
open RationalMetricTraceInequalities (hsNormSq_congr_matEq rectMetricAdjoint subst_rectMetricAdjoint)
open RationalSignedPairing (moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {active : Bool} {U W B K : PTm 2}
variable {q p d f G H A m s N x w y b z : PTm n}

namespace RationalMatrixFamilies

theorem mass_agrees (G H : PTm n) (h : Γ ⊢[PRAAx] agrees U W N x w s) :
    Γ ⊢[PRAAx] mass U G H s N x ≐ mass W G H s N w := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] with [h] using [subst_agrees,subst_cross,subst_term,subst_rationalEq]
  simp only [RationalFiniteSum.term,inst2_diagSumBody]
  exact rationalEq_of_eq ((cross_at _ _ _ _ _ _ _ hi hi).eqTrans
    ((hsNormSq_congr_matEq (agrees_at h hi)).eqTrans (cross_at _ _ _ _ _ _ _ hi hi).eqSymm))

end RationalMatrixFamilies

namespace RationalProjectedEnergy

open RationalMatrixFamilies (agrees subst_agrees agrees_at mass_agrees)

namespace Regular

theorem axisMass_agrees (active : Bool) (H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] agrees U W (total q p d f) x w s) :
    Γ ⊢[PRAAx] axisMass active U q p d f H s x ≐ axisMass active W q p d f H s w := by
  apply mass_agrees
  unfold agrees
  ipra_enter [hi] with [hq,hp,h] using [subst_agrees,subst_factorSize,subst_total,subst_args,
    subst_inst2,subst_matEq]
  ipra_rw [moved_at,moved_at,axis_at] using [subst_inst2,subst_matEq]
  exact agrees_at h (axis_lt active hq hp hi)

def rawDifference (W B : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  let u := sndT (var 1)
  matSub (inst2 W (var 0) (fstT u)) (inst2 B (var 0) (sndT u)) s s

def rawData (s w y : PTm n) := pairT s (pairT w y)
ipra_subst rawData

theorem rawDifference_at (W B : PTm 2) (s w y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rawDifference W B) i (rawData s w y) ≐ matSub (inst2 W i w) (inst2 B i y) s s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,rawData s w y] (rawDifference W B) ≐ _
  simp only [rawDifference,subst_matSub,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [rawData,subst_inst2,subst_matSub]

theorem raw_agrees (B : PTm 2) (y : PTm n) (r : Γ ⊢[PRAAx] amplitudeRows U W G H A m s N x w) :
    let e := defectData (rectMetricAdjoint G H A m s) A s m x y
    Γ ⊢[PRAAx] agrees (rawDifference W B) (defectBody U B) N (rawData s w y) e s := by
  dsimp only [agrees]
  ipra_enter [hi] with [r] using [subst_amplitudeRows,subst_inst2,subst_matEq,subst_rawData,
    subst_defectData,subst_rectMetricAdjoint]
  ipra_rw [rawDifference_at,defect_at] using [subst_matEq]
  exact matSub_congr_matEq (amplitudeRows_at r hi) (matEq_refl _ _ _)

def rawEstimate (active : Bool) (W B K : PTm 2) (q p d f H s b w y z : PTm n) :=
  let J := Samples.size K (factorModulus active q p) d f z
  rationalLE (multiply (natCode (pw b (num 12)))
    (axisMass active (rawDifference W B) q p d f H s (rawData s w y))) (natCode (J*s))

ipra_subst rawEstimate [subst_rationalLE,subst_multiply,subst_natCode,subst_axisMass,subst_rawData,
  Samples.subst_size,subst_factorModulus]

end Regular

open Regular (rawEstimate amplitudeRows axisMass_agrees raw_agrees)

theorem ProjectionData.level_of_amplitudes (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (r : Γ ⊢[PRAAx] amplitudeRows U W G H A m s (total q p d f) x w)
    (cap : Γ ⊢[PRAAx] rawEstimate active W D.model K q p d f H s b w D.modelArg z) :
    Γ ⊢[PRAAx] D.levelEstimate active U K q p d f G H A m s b x z :=
  rationalLE_congr (multiply_congr (.eqRefl _)
    (axisMass_agrees active H hq hp (raw_agrees D.model D.modelArg r))) (.eqRefl _) cap

#print axioms RationalMatrixFamilies.mass_agrees
#print axioms Regular.axisMass_agrees
#print axioms ProjectionData.level_of_amplitudes

end RationalProjectedEnergy
end LeanProofs.IPRA.Analysis
