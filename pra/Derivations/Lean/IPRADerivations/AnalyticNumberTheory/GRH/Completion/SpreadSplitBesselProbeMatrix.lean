import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKeptCompose

/-! Evaluate a trace against a rectangular test matrix. The input
and test can have different entries. No isometry is required of
either matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_congr
  positive_natural subst_positive)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadMatrixTrace (same subst_same read chain pre post flip tr subst_tr trace_eq)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadClassPairing (combination subst_combination character character_at coeff symmetrize)
open SpreadGramError (inner subst_inner)
open SpreadLevelScale (coefficient share)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open SpreadClassPairing (combination_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def probeData (V F N l u : PTm n) := pairT V (frameData F N l u)

def probe (E : PTm 2) : PTm 2 :=
  let a := sndT (var 1)
  let N := fstT (fstT a)
  let l := sndT (fstT a)
  rightMap (adjoint (fstT (var 1)) N l) (inst2 (moved E) (var 0) a) l N l

ipra_subst probeData

theorem probe_at (E : PTm 2) (g V F N l u : PTm n) :
    Γ ⊢[PRAAx] inst2 (probe E) g (probeData V F N l u) ≐
      rightMap (adjoint V N l) (inst2 (moved E) g (frameData F N l u)) l N l := by
  change Γ ⊢[PRAAx] Syn.subst ![g,probeData V F N l u] (probe E) ≐ _
  simp only [probe,probeData,subst_rightMap,subst_adjoint,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) V (frameData F N l u)
  have b := snd_pair (Γ := Γ) V (frameData F N l u)
  have t := b.fstE
  ipra_congr (rightMap (adjoint (var 0) (var 1) (var 2)) (var 3) (var 2) (var 1) (var 2) : PTm 4)
    with [a,t.fstE,t.sndE,congrInst2 (moved E) (Prf.eqRefl g) b]

theorem probe_cell (E : PTm 2) (g V F N l u i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l) :
    Γ ⊢[PRAAx] cell (inst2 (probe E) g (probeData V F N l u)) i j ≐
      scalarDot (adjoint V N l) (inst2 (moved E) g (frameData F N l u)) N i j := by
  ipra_rw [probe_at] using [subst_cell]
  exact right_map_cell _ _ _ _ _ _ _ hi hj

theorem probe_sum (X E : PTm 2) (V F G N l x u : PTm n) :
    let Q := combination X E G N x u
    Γ ⊢[PRAAx] same (rightMap (adjoint V N l) (rightMap Q F N N l) l N l)
      (combination X (probe E) G l x (probeData V F N l u)) l l := by
  dsimp only
  have h := applied (Γ := Γ) X E F G N l x u
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h] using [subst_rightMap,subst_combination,subst_adjoint,
    subst_probeData,subst_weighted,subst_cell]
  refine (weighted_left _ _ _ _ _ _ _ _ _ _ _ _ h hi hj).eqSymm.eqTrans
    (Prf.eqTrans ?_ (combination_at _ _ _ _ _ _ _ _ hi hj).eqSymm)
  unfold SpreadGramError.inner
  ipra_qsum_congr [hg] with [hi,hj] using [subst_args,subst_adjoint,subst_frameData,subst_probeData]
  refine Prf.eqTrans ?_ ((combo_at _ _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (probe_cell E _ _ _ _ _ _ _ _ hi hj))).eqSymm
  unfold scalarDot
  ipra_qsum_congr [hk] using [subst_scalarData,subst_point,subst_args,subst_adjoint,subst_frameData]
  exact (sweep_at X (moved E) _ _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms probe_at
#print axioms probe_cell
#print axioms probe_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
