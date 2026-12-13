import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeTranspose

/-! Expand a single sparse term by all source addresses. The Kronecker
delta selects its original term with no normalization hypothesis on the input. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul canonical_congr qmul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalFubini (row_entry column_entry row_sum_at column_sum_at)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiply_body_at multiplyBody)
open GaussianRationalMatrixFiniteSums (deltaBody delta_body_at sum_delta_canonical)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate : PTm 2 := entry (var 1) (var 0)

theorem coordinate_at (x i : PTm n) : inst2 coordinate i x = entry x i := by
  simp only [inst2,coordinate,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def incidenceGrid : PTm 3 :=
  qmul (inst3 incidence (var 0) (var 1) (fstT (var 2))) (entry (sndT (var 2)) (var 1))

theorem incidence_grid_at (M i x a u : PTm n) :
    Γ ⊢[PRAAx] inst3 incidenceGrid a u (pairT (pairT M i) x) ≐
      qmul (inst3 incidence a u (pairT M i)) (entry x u) := by
  ipra_eval [incidenceGrid,subst_inst3,subst_qmul,subst_entry]
  exact qmul_congr (incidence_at _ _ _ _).eqSymm (.eqRefl _)

theorem incidence_row_cell (M i x a u : PTm n) :
    let c := cell M i a
    Γ ⊢[PRAAx] inst2 (GaussianRationalFubini.rowBody incidenceGrid) u
      (pairT a (pairT (pairT M i) x)) ≐
      inst2 (GaussianRationalMatrixFiniteSums.deltaBody (GaussianRationalFiniteSum.multiplyBody coordinate)) u (pairT (fstT c) (pairT (sndT c) x)) := by
  intro c
  refine (row_entry _ _ _ _).eqTrans ((incidence_grid_at _ _ _ _ _).eqTrans ?_)
  refine (qmul_congr (incidence_at _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (qmul_associative _ _ _).eqTrans (Prf.eqTrans ?_ (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm)
  have h := multiply_body_at (Γ := Γ) coordinate (sndT c) u x
  rw [coordinate_at] at h
  exact qmul_congr (.eqRefl _) h.eqSymm

theorem incidence_row (M i x a U : PTm n)
    (bound : Γ ⊢[PRAAx] lt (fstT (cell M i a)) U) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row incidenceGrid a U (pairT (pairT M i) x) ≐
      inst2 linearTerm a (linearData M x i) := by
  have read := multiply_body_at (Γ := Γ) coordinate (sndT (cell M i a)) (fstT (cell M i a)) x
  rw [coordinate_at] at read
  refine Prf.eqTrans ?_ ((sum_delta_canonical _ _ _ _ bound
    (canonical_congr read (qmul_canonical _ _))).eqTrans (read.eqTrans (linear_term_at _ _ _ _).eqSymm))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hu] using [subst_pairT,subst_cell]
  rw [← GaussianRationalFubini.row_body_at]
  exact incidence_row_cell _ _ _ _ _

#print axioms coordinate_at
#print axioms incidence_grid_at
#print axioms incidence_row_cell
#print axioms incidence_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
