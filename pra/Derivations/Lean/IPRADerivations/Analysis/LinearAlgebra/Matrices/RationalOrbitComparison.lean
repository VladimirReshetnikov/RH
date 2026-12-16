import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCompression
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalClearedComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInnerYoung
import IPRADerivations.Combinatorics.WeightedTests.SpreadPortionComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyWeights

/-! # Compare an orbit with an arbitrary approximating family

Use Young's inequality before clearing denominators. The orbit, the
approximation and the error each retain their own integer weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixAlgebra
open RationalMatrixFamilies (squares squareData scaleOf subst_squareData subst_scaleOf square_at)
open RationalClearedSums (cleared clears_at weights params subst_params clear_comparison)
open RationalMatrixAverages (defectBody defectData defect_at subst_defectData)
open RationalMetricTraceInequalities (rectMetricAdjoint subst_rectMetricAdjoint hsNormSq
  hsNormSq_congr_matEq subst_hsNormSq)
open RationalMatrixTraceAndProjectors (matSub)
open RationalFiniteSum (denominator subst_denominator)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalAlgebra (multiply_congr)
open LeanProofs.IPRA.Combinatorics.WeightedTests (comparison)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gapData (G H A m s y r : PTm n) :=
  defectData (rectMetricAdjoint G H A m s) A s m y r

ipra_subst gapData [subst_defectData,subst_rectMetricAdjoint]

theorem compare_row (U B : PTm 2) (A y r t : PTm n) {G H N m s i : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let Z := defectBody U B
    let z := gapData G H A m s y r
    let D := denominator (orbitTerm U) N (orbitData G H A m s y)
    let F := scaleOf B H s N r
    let E := scaleOf Z H s N z
    Γ ⊢[PRAAx] le (t*(F*E*inst2 (weights (orbitTerm U)) i (weightData U G H A N m s y)))
      ((t+one)*(D*E*inst2 squares i (squareData B H s N r))+
        t*(t+one)*(D*F*inst2 squares i (squareData Z H s N z))) := by
  intro Z z D F E
  let L := rectMetricAdjoint G H A m s
  let X := matMul (matMul L (inst2 U i y) s m m) A s m s
  have row := clears_at (cleared _ _ _ (orbit_nonnegative U A N y gs gp hs hp)) hi
  have eq : Γ ⊢[PRAAx] hsNormSq H H X s s ≐ inst2 (orbitTerm U) i (orbitData G H A m s y) :=
    (hsNormSq_congr_matEq (matMul_assoc L (inst2 U i y) A s m m s)).eqTrans
      (orbit_term U A y i gs gp hs hp).eqSymm
  have gap : Γ ⊢[PRAAx] hsNormSq H H (matSub X (inst2 B i r) s s) s s ≐
      hsNormSq H H (inst2 Z i z) s s :=
    hsNormSq_congr_matEq (matEq_of_eq (defect_at U B L A s m y r i).eqSymm)
  exact clear_comparison
    (rationalEq_trans (rationalEq_of_eq (multiply_congr (.eqRefl _) eq)) row)
    (square_at B r hs hp hi)
    (rationalEq_trans (rationalEq_of_eq (multiply_congr (.eqRefl _) gap)) (square_at Z z hs hp hi))
    (hs_young X (inst2 B i r) t hs hp hs hp)

theorem compare_orbit (U B : PTm 2) (A N y r t : PTm n) {G H m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let Z := defectBody U B
    let z := gapData G H A m s y r
    Γ ⊢[PRAAx] comparison (weights (orbitTerm U)) squares squares N
      (weightData U G H A N m s y) (squareData B H s N r) (squareData Z H s N z)
      (denominator (orbitTerm U) N (orbitData G H A m s y)) (scaleOf B H s N r) (scaleOf Z H s N z)
      t (t+one) (t*(t+one)) := by
  dsimp only [comparison,weightData]
  ipra_enter [hi] with [gs,gp,hs,hp] using [subst_symmetric,subst_positivePivots,subst_inst2,
    subst_orbitData,subst_params,subst_denominator,subst_squareData,subst_scaleOf,subst_gapData]
  exact compare_row U B _ _ _ _ gs gp hs hp hi

#print axioms compare_orbit

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
