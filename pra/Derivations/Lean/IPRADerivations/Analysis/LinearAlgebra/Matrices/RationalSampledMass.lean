import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCutMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledDefect
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSamples

/-! # Reducing the sampled defect estimate to one level

Use the sampled translate whose active factor is the identity.
Covariance and isometry identify each retained squared norm with
the squared norm restricted to the active coordinate subgroup. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalMatrixAverages (defectBody defectData subst_defectData)
open RationalMatrixFamilies (mass)
open RationalMetricTraceInequalities (hsNormSq hsNormSq_congr_matEq hsNormSq_unitary_left
  subst_hsNormSq rectMetricAdjoint subst_rectMetricAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side : Bool} {U B K rev : PTm 2}
variable {q p d f G H A m s g i j x y a b : PTm n}

def filteredRows (side : Bool) (U B K : PTm 2) (q p d f G H A m s x y a b : PTm n) :=
  sampleRows side U B (Samples.locate K) (sgB K) G H A m s
    (Samples.length K q p d f a b) (total q p d f) x y (args q p d f)
    (Samples.data q p d f a b) (factorModulus side a b)

ipra_subst filteredRows [subst_sampleRows,Samples.subst_length,subst_total,Simultaneous.subst_args,
  Samples.subst_data,subst_factorModulus]

theorem filtered_pair (h : Γ ⊢[PRAAx] filteredRows side U B K q p d f G H A m s x y a b)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p d f))
    (ka : Γ ⊢[PRAAx] neg (inst2 K i a ≐ zero)) (kb : Γ ⊢[PRAAx] neg (inst2 K j b ≐ zero)) :
    Γ ⊢[PRAAx] sampleRow side U B (sgB K) G H A m s (total q p d f) (pairRank q p d f i j)
      x y (args q p d f) (factorModulus side a b) := by
  have cov := Samples.covers hi hj ka kb
  have e := sampleRows_at h cov.andE₁
  ipra_rw [cov.andE₂] at e using [subst_sampleRow]
  exact e

theorem filtered_axis (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ka : Γ ⊢[PRAAx] neg (inst2 K zero a ≐ zero)) (kb : Γ ⊢[PRAAx] neg (inst2 K zero b ≐ zero))
    (h : Γ ⊢[PRAAx] filteredRows side U B K q p d f G H A m s x y a b)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (keep : Γ ⊢[PRAAx] neg (inst2 K (factorRank side q p d f g) (factorModulus side a b) ≐ zero)) :
    let i := axisRank side q p d f (factorRank side q p d f g)
    Γ ⊢[PRAAx] sampleRow side U B (sgB K) G H A m s (total q p d f) i x y (args q p d f)
      (factorModulus side a b) := by
  cases side
  · exact filtered_pair h (leftRank_lt hq hg) (Tuple.total_pos d f hp) keep kb
  · exact filtered_pair h (Tuple.total_pos d f hq) (rightRank_lt hp hg) ka keep

theorem filtered_uniform (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ka : Γ ⊢[PRAAx] neg (inst2 K zero a ≐ zero)) (kb : Γ ⊢[PRAAx] neg (inst2 K zero b ≐ zero))
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (h : Γ ⊢[PRAAx] filteredRows side U B K q p d f G H A m s x y a b) :
    let e := defectData (rectMetricAdjoint G H A m s) A s m x y
    Γ ⊢[PRAAx] uniformFibers side K (defectBody U B) q p d f H s e (factorModulus side a b) := by
  dsimp only [uniformFibers]
  ipra_enter [hg,keep] with [hq,hp,ka,kb,act,h] using [subst_filteredRows,subst_inst2,
    subst_leftAction,subst_factorModulus,subst_hsNormSq,subst_axisRank,subst_factorRank,
    subst_defectData,subst_rectMetricAdjoint,subst_total,Simultaneous.subst_args]
  ipra_scope g sh Δ shifting [A]
  have row := filtered_axis hq hp ka kb h hg keep
  have hi := axis_lt side hq hp (factor_lt side hq hp hg)
  have ht := factor_lt (!side) hq hp hg
  have e := defect_covariance A' act hi row.andE₂.andE₂.andE₁ row.andE₂.andE₂.andE₂
  have atg := fiberCovariance_at e (axis_lt (!side) hq hp ht) (axis_other side hq hp ht)
  ipra_rw [axis_product side hq hp hg] at atg using [RationalMatrixAlgebra.subst_matEq,subst_inst2]
  exact ((hsNormSq_congr_matEq atg).eqTrans (hsNormSq_unitary_left _ _ _ _ _ _ row.andE₂.andE₁)).eqSymm

theorem sampled_mass {D : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ka : Γ ⊢[PRAAx] neg (inst2 K zero a ≐ zero)) (kb : Γ ⊢[PRAAx] neg (inst2 K zero b ≐ zero))
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (h : Γ ⊢[PRAAx] filteredRows side U B K q p d f G H A m s x y a b)
    (oneLevel : Γ ⊢[PRAAx] rationalLE
      (multiply (natCode D) (axisMass (!side) (defectBody U B) q p d f H s
        (defectData (rectMetricAdjoint G H A m s) A s m x y)))
      (natCode (Samples.size K (factorModulus (!side) q p) d f (factorModulus (!side) a b)*s))) :
    let X := cut side (sgB K) (defectBody U B)
    let v := sampledData G H A m s x y (args q p d f) (factorModulus side a b)
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (mass X H H s (total q p d f) v))
      (natCode (Samples.length K q p d f a b*s)) := by
  refine cut_bound hq hp (filtered_uniform hq hp ka kb act h) ?_ oneLevel
  cases side
  · exact mul_comm _ _
  · exact .eqRefl _

#print axioms filtered_pair
#print axioms filtered_uniform
#print axioms sampled_mass

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
