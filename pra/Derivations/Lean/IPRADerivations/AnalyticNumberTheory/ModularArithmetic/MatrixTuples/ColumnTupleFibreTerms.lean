import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleFibreCommutant

/-! # Individual summands in a coarse tuple trace

The j-th summand is a trace at the product of the starting
rank with the displacement indexed by j. This product reduces
to the same coarse rank for every j. -/

set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 25200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalMatrixAlgebra
open RationalMatrixAverages (testBody test_body_at)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_mul_cyclic)
open RationalProjectedEnergy.Regular (pointAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m a i j : PTm n}

def fibreRank (Q p m i j : PTm n) := tupleMul Q m i (tupleDisplacement Q p m j)

def fibreTraceData (Q p m O i : PTm n) :=
  let N := Tuple.total Q m one
  RationalMatrixAverages.testData (matMul O (tupleOperator Q m i) N N N)
    N (pairT N (fibreData Q p m))

ipra_subst fibreRank [subst_tupleMul,subst_tupleDisplacement]
ipra_subst fibreTraceData [RationalMatrixAverages.subst_testData,subst_matMul,subst_tupleOperator,
  Tuple.subst_total,subst_pairT,subst_fibreData]

theorem tupleMul_zero_right (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    Γ ⊢[PRAAx] tupleMul p m i zero ≐ i := by
  have hz : Γ ⊢[PRAAx] lt zero (Tuple.total p m one) := Tuple.total_pos m one hp
  have e := tupleWord_mul_modular hp hm hi hz
  ipra_rw [tupleWord_zero_modular hp hm,PackedRectangle.mul_unit hp (tupleWord_lt_modular hp hm i)]
    at e using [PackedRectangle.subst_mul]
  exact (tupleReads.index_modular hp hm (.andI (tupleMul_lt_modular hp hi hz) e)).eqSymm.eqTrans
    (frameTuple_tupleWord_modular hp hm hi)

theorem fibreRank_spec (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total (pw p a) m one)) :
    let Q := pw p a
    let k := fibreRank Q p m i j
    Γ ⊢[PRAAx] lt k (Tuple.total Q m one) ⋏ tupleBase Q p m k ≐ tupleBase Q p m i := by
  have hQ := le_trans hp (le_base_pw ha)
  have hd := Common.dvd_pw p ha
  have b := tupleDisplacement_lt hp hm ha hj
  refine .andI (tupleMul_lt_modular hQ hi b) ((tupleBase_mul hp hQ hm hd hi b).eqTrans ?_)
  have h := (tupleBase_read hp hQ hm hd hi).andE₁
  refine (tupleMul_eq _ _ (.eqRefl _) (tupleDisplacement_zero hp hm ha hj)).eqTrans ?_
  exact tupleMul_zero_right hp hm h

theorem fibre_trace_term (O : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total (pw p a) m one)) :
    let Q := pw p a
    Γ ⊢[PRAAx] inst2 (testBody (pointAction (fibrePermutation true))) j (fibreTraceData Q p m O i) ≐
      RationalMatrixAverages.test (tupleOperator Q m (fibreRank Q p m i j)) O (Tuple.total Q m one) := by
  have e := tupleOperator_mul_modular (le_trans hp (le_base_pw ha)) hi (tupleDisplacement_lt hp hm ha hj)
  let Q := pw p a
  let N := Tuple.total Q m one
  let X := tupleOperator Q m i
  let Y := tupleOperator Q m (tupleDisplacement Q p m j)
  let D := matMul O X N N N
  have b := test_body_at (Γ := Γ) (pointAction (fibrePermutation true)) D N (pairT N (fibreData Q p m)) j
  have h := matMul_congr_right D N N N (matEq_of_eq (fibre_operator (Γ := Γ) Q p m j))
  exact ipra_chain [b,matTrace_congr_matEq h,matTrace_congr_matEq (matMul_assoc O X Y N N N N),
    matTrace_congr_matEq (matMul_congr_right O N N N (matEq_symm e)),
    matTrace_mul_cyclic O (tupleOperator Q m (fibreRank Q p m i j)) N N]

#print axioms tupleMul_zero_right
#print axioms fibreRank_spec
#print axioms fibre_trace_term

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
