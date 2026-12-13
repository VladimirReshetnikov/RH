import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorAggregate

/-! The disjoint target bound only spends a single copy of the
similitude grid, independent of the number of target ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}




open SpreadResidueInjection (count_lower)

def traceHit (s e p q w : PTm n) :=
  eqb (fstT (pairChecks p q (halfRank s e) (residual s e) zero zero w)) (pairT one one)

def traceBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  traceHit (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def traceCount (s e p q : PTm n) :=
  ap2 (sumF traceBody) (volume (p*q) (halfRank s e)) (matchData s e p q)

ipra_subst traceHit [subst_eqb,subst_pairChecks,subst_halfRank,subst_residual]

theorem trace_at (s e p q i : PTm n) :
    Γ ⊢[PRAAx] inst2 traceBody i (matchData s e p q) ≐ traceHit s e p q i := by
  ipra_eval [traceBody,matchData,subst_traceHit]

theorem trace_hit (s e : PTm n) (h : Γ ⊢[PRAAx] passes s e p k q l w) :
    Γ ⊢[PRAAx] traceHit s e p q w ≐ one := by
  have f := h.andE₂.andE₂.andE₁
  exact eqb_of_eq ((fst_pair _ _).eqTrans
    (congrPairT (sameBit_of_same f.andE₁) (sameBit_of_same f.andE₂)))

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q)
include hp hk hq

theorem joint_hit (hi : Γ ⊢[PRAAx] lt i (total s e p k q)) :
    Γ ⊢[PRAAx] inst2 traceBody (joint s e p k q i) (matchData s e p q) ≐ one := by
  have t := target_spec s e hi
  have x := iso_sound s e hp hk hq t.andE₁ t.andE₂
  exact (trace_at _ _ _ _ _).eqTrans (trace_hit s e (map_word s e hp hk hq t.andE₁ x.andE₁).andE₂.andE₁)

theorem trace_bound : Γ ⊢[PRAAx] le (total s e p k q) (traceCount s e p q) := by
  refine le_congr (Common.mul_one_right _) (.eqRefl _)
    (count_lower jointF jointG traceBody _ _ (targetArgs s e p k q) (matchData s e p q) one ?_)
  ipra_enter [hi] with [hp,hk,hq] using [subst_prime,subst_targetArgs,subst_total,subst_volume,
    subst_halfRank,subst_matchData]
  have t := joint_lt _ _ hp hk hq hi
  refine .andI (lt_congr (jointF_at _ _ _ _ _ _).eqSymm (.eqRefl _) t) (.andI ?_ ?_)
  · exact (congrInst2 jointG (jointF_at _ _ _ _ _ _) (.eqRefl _)).eqTrans (joint_cancel _ _ hp hk hq hi)
  · exact le_congr (.eqRefl _) ((congrInst2 traceBody (jointF_at _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (joint_hit _ _ hp hk hq hi)).eqSymm (le_refl _)

#print axioms trace_at
#print axioms trace_hit
#print axioms joint_hit
#print axioms trace_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
