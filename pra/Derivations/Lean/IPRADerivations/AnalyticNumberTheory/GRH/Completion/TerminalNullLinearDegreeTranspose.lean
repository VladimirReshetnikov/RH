import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeNetwork

/-! Transpose a sparse list of weighted source addresses. Each source
gets one term per original slot, summing weights at repeated addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalFiberVandermonde (delta subst_delta table subst_table table_lookup)
open GaussianRationalFubini (column subst_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def incidence : PTm 3 :=
  let c := cell (fstT (var 2)) (sndT (var 2)) (var 0)
  qmul (delta (fstT c) (var 1)) (sndT c)

theorem incidence_at (M i a u : PTm n) :
    Γ ⊢[PRAAx] inst3 incidence a u (pairT M i) ≐
      qmul (delta (fstT (cell M i a)) u) (sndT (cell M i a)) := by
  ipra_eval [incidence,subst_qmul,subst_delta,subst_cell]

def transposeWeight (M m i u : PTm n) :=
  GaussianRationalFubini.column incidence u m (pairT M i)
ipra_subst transposeWeight [subst_column]

def transposeBody : PTm 3 :=
  pairT (var 1) (transposeWeight (fstT (var 2)) (sndT (var 2)) (var 1) (var 0))

def sparseTranspose (M m N U : PTm n) :=
  table transposeBody U N (pairT M m)
ipra_subst sparseTranspose [subst_table]

theorem sparse_transpose_at (M m N U u i : PTm n)
    (hu : Γ ⊢[PRAAx] lt u U) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (sparseTranspose M m N U) u i ≐ pairT i (transposeWeight M m i u) := by
  refine (table_lookup transposeBody _ _ _ _ _ hu hi).eqTrans ?_
  ipra_eval [transposeBody,subst_pairT,subst_transposeWeight]

theorem sparse_transpose_range (M m N U : PTm n) :
    Γ ⊢[PRAAx] linearInRange (sparseTranspose M m N U) N U N := by
  unfold linearInRange rowInRange
  ipra_enter [hu,hi] using [subst_sparseTranspose,subst_cell]
  exact lt_congr (sparse_transpose_at _ _ _ _ _ _ hu hi).fstE.eqSymm (.eqRefl _) hi

#print axioms incidence_at
#print axioms sparse_transpose_at
#print axioms sparse_transpose_range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
