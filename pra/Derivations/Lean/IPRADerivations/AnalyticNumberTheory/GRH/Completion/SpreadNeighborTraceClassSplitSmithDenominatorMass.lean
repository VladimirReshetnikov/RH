import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorGrid

/-! Charge the isometry second moment against one similitude grid per
source, then cancel a full sample factor from the mass inequality. -/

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




ipra_subst traceCount [subst_ap2,subst_volume,subst_halfRank,subst_matchData]

theorem raw_row (s e p k : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB rawIso) k (pairT (sampleSize s e) (data s e p)) ≐ total s e p k p := by
  refine (oB_at _ _ _ _).eqTrans ?_
  unfold total Foundations.DisjointSums.Sp
  apply sum_congr_bounded
  ipra_enter [_hl] using [subst_sampleSize,subst_data,subst_targetArgs,subst_inst2]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact (rawIso_at _ _ _ _ _).eqTrans (target_counts _ _ _ _ _ _).eqSymm

theorem trace_moment (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (pairSum rawIso s e p) (sampleSize s e * traceCount s e p p) := by
  refine le_congr (.eqRefl _) (sum_const_param _ _) ?_
  unfold pairSum
  apply sum_le_params
  ipra_enter [hk] with [hp] using [subst_sampleSize,subst_data,subst_prime,subst_traceCount]
  rw [show ∀ (u x : PTm (n+1)), inst2 (var 1 : PTm 2) u x = x by simp [inst2]]
  exact le_congr (raw_row _ _ _ _).eqSymm (.eqRefl _) (trace_bound _ _ hp (Common.le_of_lt_succ hk) hp)

theorem trace_mass (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (sampleSize s e * common s e p) (mass s e p * traceCount s e p p) := by
  have g := le_trans (sample_mass s e hp) (mul_le_mul_left _ (trace_moment s e hp))
  exact mul_le_cancel_at (d := sampleSize s e) (c := halfRank s e) (.eqRefl _)
    (le_congr (by ipra_ring) (by ipra_ring) g)

#print axioms raw_row
#print axioms trace_moment
#print axioms trace_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
