import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTuplePrincipal
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleQuotient
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleRotation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionRelabel

/-! # Repeated labels for the principal subgroup

Index translations by all fine ranks. The displacement selector
commutes with left multiplication by any selected translation,
because that multiplication keeps the chosen representative fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 21200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (routes routesAt subst_routesAt)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m a i j : PTm n}

def displacementRank : PTm 2 :=
  tupleDisplacement (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem displacementRank_at (Q p m i : PTm n) :
    Γ ⊢[PRAAx] inst2 displacementRank i (levelData Q p m) ≐ tupleDisplacement Q p m i := by
  unfold levelData
  ipra_eval! [displacementRank,subst_tupleDisplacement]

theorem tupleDisplacement_mul (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total (pw p a) m one)) :
    let Q := pw p a
    let t := tupleDisplacement Q p m i
    Γ ⊢[PRAAx] tupleDisplacement Q p m (tupleMul Q m t j) ≐
      tupleMul Q m t (tupleDisplacement Q p m j) := by
  have hQ := le_trans hp (le_base_pw ha)
  have h := (tupleDisplacement_fibre hp hm ha hi hj).andE₁
  have r := (tupleRepresentative_spec hp hm ha hj).andE₁
  have e := Tuple.permutation_assoc hQ (tupleDisplacement_lt hp hm ha hi) hj (tupleInv_lt hQ r)
  refine Prf.eqTrans ?_ e
  apply tupleMul_eq _ _ (.eqRefl _)
  unfold tupleRepresentative
  ipra_rw [h] using [subst_tupleInv,subst_tupleBase]

private theorem congrDisplacement (Q p m : PTm n) (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] tupleDisplacement Q p m i ≐ tupleDisplacement Q p m j := by
  ipra_rw [h] using [subst_tupleDisplacement]

theorem displacementRank_mul (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total (pw p a) m one)) :
    let Q := pw p a
    let s := fun u => inst2 displacementRank u (levelData Q p m)
    Γ ⊢[PRAAx] s (tupleMul Q m (s i) j) ≐ tupleMul Q m (s i) (s j) := by
  have l := displacementRank_at (Γ := Γ) (pw p a) p m i
  have r := displacementRank_at (Γ := Γ) (pw p a) p m j
  exact ipra_chain [displacementRank_at _ _ _ _,
    congrDisplacement _ _ _ (tupleMul_eq _ _ l (.eqRefl _)),tupleDisplacement_mul hp hm ha hi hj,
    ← tupleMul_eq _ _ l r]

theorem displacement_routes (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) :
    let Q := pw p a
    Γ ⊢[PRAAx] routes (Tuple.permutation false) displacementRank (Tuple.total Q m one)
      (Tuple.args Q m one) (levelData Q p m) := by
  unfold routes
  ipra_enter [hi] with [hp,hm,ha] using [Tuple.subst_total,Tuple.subst_args,subst_levelData,subst_routesAt]
  refine .andI (lt_congr (displacementRank_at _ _ _ _).eqSymm (.eqRefl _)
    (tupleDisplacement_lt hp hm ha hi)) ?_
  ipra_enter [hj] with [hp,hm,ha,hi] using [Tuple.subst_total,Tuple.subst_args,subst_levelData,
    subst_pairT,subst_inst2]
  exact displacementRank_mul hp hm ha hi hj

#print axioms displacementRank_at
#print axioms tupleDisplacement_mul
#print axioms displacementRank_mul
#print axioms displacement_routes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
