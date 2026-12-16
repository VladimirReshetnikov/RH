import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageSquare
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyOverlap

/-! # Second moment after restricting the source

The contraction is pairwise in the translate indices. The matrices
need not form a group or act by isometries for this step. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matSub subst_matSub subst_matTrace matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector selfAdjoint subst_selfAdjoint
  selfAdjoint_id rectMetricAdjoint subst_rectMetricAdjoint matrix_greedy_energy_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMetricTraceInequalities (selfAdjoint_mul_adjoint_left rectMetricAdjoint_mul
  hsNormSq_congr_matEq hsNormSq_left_projector_le)
open RationalMatrixTraceAndProjectors (metricAdjoint_eq_of_self_adjoint)

open RationalMatrixTraceAndProjectors (matTrace_mul_cyclic)
open RationalMetricTraceInequalities (hsNormSq hsNormSq_right_projector_le rectMetricAdjoint_invol)
open private matMul_congr_matEq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
open RationalGreedySubspaceSelection (matAvg subst_matAvg translateEnergyBody greedy199Param
  subst_greedy199Param inst2_translateEnergyBody)
open RationalMatrixAverages (average_square_le pairLe testLe test subst_test)

def meanEnergy (U : PTm 2) (G H A N m s y : PTm n) :=
  matAvg (translateEnergyBody U) N (greedy199Param G H A m s y) m

ipra_subst meanEnergy [subst_matAvg,subst_greedy199Param]

def moment (U : PTm 2) (G H A N m s y : PTm n) :=
  let E := meanEnergy U G H A N m s y
  test E E m

ipra_subst moment [subst_test,subst_meanEnergy]

theorem energy_congr {G H X Y m s : PTm n} (eq : Γ ⊢[PRAAx] matEq X Y m s) :
    Γ ⊢[PRAAx] matEq (energy G H X m s) (energy G H Y m s) m m :=
  matMul_congr_matEq eq (RationalMetricTraceInequalities.rectMetricAdjoint_congr_matEq eq)

theorem test_congr {A B C D m : PTm n} (h : Γ ⊢[PRAAx] matEq A C m m)
    (e : Γ ⊢[PRAAx] matEq B D m m) :
    Γ ⊢[PRAAx] test A B m ≐ test C D m :=
  matTrace_congr_matEq (matMul_congr_matEq h e)

theorem restrict_pair (U : PTm 2) (A i j y : PTm n) {G H Q m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hq : Γ ⊢[PRAAx] orthProjector H Q s) :
    let F := translateEnergyBody U
    let x := greedy199Param G H (matMul A Q m s s) m s y
    let z := greedy199Param G H A m s y
    Γ ⊢[PRAAx] rationalLE (test (inst2 F i x) (inst2 F j x) m) (test (inst2 F i z) (inst2 F j z) m) := by
  intro F x z
  let W (g : PTm n) := matMul (inst2 U g y) A m m s
  have left (g : PTm n) : Γ ⊢[PRAAx] matEq (energy G H (matMul (W g) Q m s s) m s)
      (inst2 F g x) m m :=
    matEq_trans (energy_congr (matMul_assoc (inst2 U g y) A Q m m s s))
      (matEq_of_eq (inst2_translateEnergyBody U g G H _ m s y).eqSymm)
  have right (g : PTm n) : Γ ⊢[PRAAx] matEq (energy G H (W g) m s) (inst2 F g z) m m :=
    matEq_of_eq (inst2_translateEnergyBody U g G H A m s y).eqSymm
  exact rationalLE_congr (test_congr (left i) (left j)) (test_congr (right i) (right j))
    (overlap_compression (W i) (W j) gs gp hs hp hq)

theorem restricted_moment (U : PTm 2) (A y : PTm n) {G H Q N m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hq : Γ ⊢[PRAAx] orthProjector H Q s) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] rationalLE (moment U G H (matMul A Q m s s) N m s y) (moment U G H A N m s y) := by
  refine average_square_le (F := translateEnergyBody U) (B := translateEnergyBody U)
    (x := greedy199Param G H (matMul A Q m s s) m s y) (y := greedy199Param G H A m s y)
    (m := m) hN ?_
  unfold pairLe testLe
  ipra_enter [hi,hj] with [gs,gp,hs,hp,hq] using [subst_symmetric,subst_positivePivots,
    subst_orthProjector,subst_rationalLE,subst_test,subst_inst2,subst_greedy199Param,subst_matMul]
  exact restrict_pair U _ _ _ _ gs gp hs hp hq

#print axioms restricted_moment

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
