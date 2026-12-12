import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramNormalization

/-! A single computed square matrix suffices for the full-space
test. Its self-adjointness and its relation to the original Gram
matrix follow without any size assumptions on the entries. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalConjugation (point_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalFiberVandermonde (delta subst_delta table table_lookup subst_table)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open SpreadMatrixTrace (same subst_same row read)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram)
open SpreadMatrixCompression (energy column_star)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def deviationEntry : PTm 3 :=
  let a := var 2
  normalized (fstT a) (fstT (sndT a)) (cell (sndT (sndT a)) (var 0) (var 1)) (delta (var 0) (var 1))

def deviation (C d b t : PTm n) := table deviationEntry d d (pairT b (pairT t C))

ipra_subst deviation

theorem deviation_at (C d b t i j : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (deviation C d b t) i j ≐ normalized b t (cell C i j) (delta i j) := by
  refine (table_lookup deviationEntry _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [inst3,deviationEntry,subst_normalized,subst_cell,subst_delta]

theorem deviation_star (C d b t : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hs : Γ ⊢[PRAAx] same (adjoint C d d) C d d) :
    Γ ⊢[PRAAx] same (adjoint (deviation C d b t) d d) (deviation C d b t) d d := by
  unfold same
  ipra_enter [hi] with [hs,ht] using [subst_adjoint,subst_same,subst_deviation]
  unfold row
  ipra_enter [hj] with [hs,ht,hi] using [subst_adjoint,subst_same,subst_deviation]
  have e := (adjoint_at _ _ _ _ _ hj hi).eqSymm.eqTrans (read hs hi hj)
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (deviation_at _ _ _ _ _ _ hj hi)).eqTrans
      ((normalized_star _ _ _ _ _ _ ht e).eqTrans (deviation_at _ _ _ _ _ _ hi hj).eqSymm))

theorem deviation_relation (C d b t : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] decomposition C (deviation C d b t) d (naturalPoint b) (naturalPoint t) := by
  unfold decomposition
  ipra_enter [hi] with [ht] using [subst_deviation,subst_naturalPoint]
  unfold part
  ipra_enter [hj] with [hi,ht] using [subst_deviation,subst_naturalPoint]
  exact (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _) (deviation_at _ _ _ _ _ _ hi hj))).eqTrans
    (normalized_relation _ _ _ _ ht)

theorem error_of_energy (Y M d b h : PTm n) (ht : Γ ⊢[PRAAx] le one (h+h))
    (small : Γ ⊢[PRAAx] positive
      (qsub (naturalPoint d) (energy (deviation (gram Y M d) d b (h+h)) d d))) :
    Γ ⊢[PRAAx] error (gram Y M d) (deviation (gram Y M d) d b (h+h)) d b h :=
  .andI (deviation_star _ _ _ _ ht (column_star _ _ _)) (.andI small (deviation_relation _ _ _ _ ht))

#print axioms error_of_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
