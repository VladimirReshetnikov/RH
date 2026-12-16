import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedAverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageMultiplication

/-! # Compress the mean energy by a commuting target projector -/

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
open RationalMatrixAverages (factors factors_average)
open RationalMetricTraceInequalities (trace_sq_compression_le)
open private selfAdjoint_translateEnergy_avg from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

def preserves (U : PTm 2) (P N m y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (Syn.shift P) (inst2 U (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift m) (Syn.shift m))
      (matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift P) (Syn.shift m) (Syn.shift m) (Syn.shift m))
      (Syn.shift m) (Syn.shift m))

ipra_subst preserves [Syn.shift_subst,Syn.subst_shift]

theorem preserves_at {U : PTm 2} {P N m y g : PTm n}
    (h : Γ ⊢[PRAAx] preserves U P N m y) (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] matEq (matMul P (inst2 U g y) m m m) (matMul (inst2 U g y) P m m m) m m := by
  ipra_elim h at g with [hg] using [preserves,subst_matEq,subst_matMul,subst_inst2]

theorem target_energy (H X s : PTm n) {G P m : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul P (energy G H X m s) m m m) P m m m)
      (energy G H (matMul P X m m s) m s) m m := by
  let D := rectMetricAdjoint G H X m s
  have gn := symmetric_positive_nonzero G m gs gp
  have adj := matEq_trans (rectMetricAdjoint_mul G G H P X m m s gn)
    (matMul_congr_right D s m m (metricAdjoint_eq_of_self_adjoint G P m gn pr.andE₂))
  refine matEq_trans (matMul_congr_left P m m m (matEq_symm (matMul_assoc P X D m m s m))) ?_
  exact matEq_trans (matMul_assoc _ D P m s m m) (matMul_congr_right _ m s m (matEq_symm adj))

theorem target_translate (U : PTm 2) (H A s y g : PTm n) {G P m : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (comm : Γ ⊢[PRAAx] matEq (matMul P (inst2 U g y) m m m) (matMul (inst2 U g y) P m m m) m m) :
    let F := translateEnergyBody U
    let x := greedy199Param G H A m s y
    let z := greedy199Param G H (matMul P A m m s) m s y
    Γ ⊢[PRAAx] matEq (matMul (matMul P (inst2 F g x) m m m) P m m m) (inst2 F g z) m m := by
  intro F x z
  let V := inst2 U g y
  have eq := matEq_trans (matEq_symm (matMul_assoc P V A m m m s))
    (matEq_trans (matMul_congr_left A m m s comm) (matMul_assoc V P A m m m s))
  refine matEq_trans (matMul_congr_left P m m m (matMul_congr_right P m m m
    (matEq_of_eq (inst2_translateEnergyBody U g G H A m s y)))) ?_
  refine matEq_trans (target_energy H _ s gs gp pr) ?_
  exact matEq_trans (energy_congr eq) (matEq_of_eq (inst2_translateEnergyBody U g G H _ m s y).eqSymm)

theorem target_average (U : PTm 2) (H A s : PTm n) {G P N m y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (h : Γ ⊢[PRAAx] preserves U P N m y) :
    Γ ⊢[PRAAx] matEq (matMul (matMul P (meanEnergy U G H A N m s y) m m m) P m m m)
      (meanEnergy U G H (matMul P A m m s) N m s y) m m := by
  refine factors_average (F := translateEnergyBody U) (B := translateEnergyBody U)
    (x := greedy199Param G H A m s y) (y := greedy199Param G H (matMul P A m m s) m s y)
    (N := N) ?_
  unfold factors
  ipra_enter [hg] with [gs,gp,pr,h] using [subst_symmetric,subst_positivePivots,subst_orthProjector,
    subst_preserves,subst_matEq,subst_matMul,subst_inst2,subst_greedy199Param]
  exact target_translate U _ _ _ _ _ gs gp pr (preserves_at h hg)

theorem projected_moment (U : PTm 2) (A : PTm n) {G H P Q N m s y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (hq : Γ ⊢[PRAAx] orthProjector H Q s)
    (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] preserves U P N m y) :
    Γ ⊢[PRAAx] rationalLE (moment U G H (matMul P (matMul A Q m s s) m m s) N m s y)
      (moment U G H A N m s y) := by
  let W := matMul A Q m s s
  have sa := selfAdjoint_translateEnergy_avg U G H W N m s y gs gp hs hp
  have eq := target_average U H W s gs gp pr h
  exact transitive (rationalLE_congr (test_congr eq eq) (.eqRefl _)
    (trace_sq_compression_le G P _ m gs gp pr sa)) (restricted_moment U A y gs gp hs hp hq hN)

#print axioms projected_moment

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
