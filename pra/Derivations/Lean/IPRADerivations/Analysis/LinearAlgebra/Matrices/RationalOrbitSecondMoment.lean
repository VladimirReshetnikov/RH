import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageTraceSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedOverlap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyInducedMetric

/-! # Reduce the second moment to one row of the orbit

Only the permutations for left multiplication and their action on
the matrices are needed. The enumeration may repeat a matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode add_monotone)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalDivision (reciprocal)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_add
  matTrace_scale matTrace_mul_cyclic)
open RationalGreedySubspaceSelection (matAvg matSum matSum_zero matSum_succ subst_matSum subst_matAvg)


open RationalPermutationSum (permutes subst_permutes)
open RationalMatrixAverages (test subst_test test_reindex)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalGreedySubspaceSelection (translateEnergyBody greedy199Param subst_greedy199Param
  matTrace_mul_matAvg_le)
open RationalIndependentColumns (isometries subst_isometries isometry_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftAt (U p q : PTm 2) (N m y w i : PTm n) :=
  permutes p q N (pairT i w) ⋏
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 U (inst2 p (var 0) (pairT (Syn.shift i) (Syn.shift w))) (Syn.shift y))
      (matMul (inst2 U (Syn.shift i) (Syn.shift y)) (inst2 U (var 0) (Syn.shift y))
        (Syn.shift m) (Syn.shift m) (Syn.shift m)) (Syn.shift m) (Syn.shift m))

ipra_subst leftAt [subst_permutes,subst_pairT,Syn.shift_subst,Syn.subst_shift]

def leftAction (U p q : PTm 2) (N m y w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    leftAt U p q (Syn.shift N) (Syn.shift m) (Syn.shift y) (Syn.shift w) (var 0))

ipra_subst leftAction [Syn.shift_subst,Syn.subst_shift]

theorem action_at {U p q : PTm 2} {N m y w i : PTm n}
    (h : Γ ⊢[PRAAx] leftAction U p q N m y w) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] leftAt U p q N m y w i := by
  ipra_elim h at i with [hi] using [leftAction,subst_leftAt]

theorem row_average (A : PTm n) {U p q : PTm 2} {G H N m s y w i : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G (inst2 U i y) m)
    (h : Γ ⊢[PRAAx] leftAt U p q N m y w i) :
    let F := translateEnergyBody U
    let z := greedy199Param G H A m s y
    let E := meanEnergy U G H A N m s y
    Γ ⊢[PRAAx] test E (inst2 F i z) m ≐ test (energy G H A m s) E m := by
  intro F z E
  refine (matTrace_mul_cyclic E (inst2 F i z) m m).eqTrans ?_
  refine test_reindex (F := F) (B := F) (x := z) (y := z) (m := m) h.andE₁ ?_
  unfold z
  ipra_enter [hj] with [gs,gp,hs,hp,iso] using [subst_symmetric,subst_positivePivots,
    subst_isMetricIsometry,subst_inst2,subst_greedy199Param,subst_test,subst_pairT,subst_energy]
  exact overlap_row U _ gs gp hs hp iso (h.andE₂.allOpen.wk.impE hj)

theorem moment_le_row (A : PTm n) {U p q : PTm 2} {G H N m s y w : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (h : Γ ⊢[PRAAx] leftAction U p q N m y w) :
    Γ ⊢[PRAAx] rationalLE (moment U G H A N m s y)
      (test (energy G H A m s) (meanEnergy U G H A N m s y) m) := by
  refine matTrace_mul_matAvg_le (translateEnergyBody U) (meanEnergy U G H A N m s y) _ N
    (greedy199Param G H A m s y) m hN ?_
  ipra_enter [hi] with [gs,gp,hs,hp,iso,h] using [subst_symmetric,subst_positivePivots,
    subst_isometries,subst_leftAction,subst_inst2,subst_rationalLE,subst_matTrace,subst_matMul,
    subst_greedy199Param,subst_test,subst_energy,subst_meanEnergy]
  exact rationalLE_congr (.eqRefl _) (row_average _ gs gp hs hp (isometry_at iso hi)
    (action_at h hi)) (reflexive _)

#print axioms moment_le_row

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
