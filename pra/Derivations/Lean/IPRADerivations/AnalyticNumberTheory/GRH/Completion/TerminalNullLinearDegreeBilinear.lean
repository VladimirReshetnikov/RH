import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeIncidence

/-! Sum the Kronecker deltas first by source, then by sparse address.
The resulting grid computes the bilinear form in both orders. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFubini (row_entry column_entry row_sum_at column_sum_at)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiply_body_at multiplyBody)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem incidence_column (M i x u m : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column incidenceGrid u m (pairT (pairT M i) x) ≐
      qmul (entry x u) (transposeWeight M m i u) := by
  refine Prf.eqTrans ?_ (sum_multiply (GaussianRationalFubini.columnBody incidence) _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ha] using [subst_pairT,subst_entry]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((incidence_grid_at _ _ _ _ _).eqTrans ?_)
  refine (qmul_commutative _ _).eqTrans (Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm)
  exact qmul_congr (.eqRefl _) (column_entry _ _ _ _).eqSymm

theorem linear_form_columns (M m i x U : PTm n) (h : Γ ⊢[PRAAx] rowInRange M m i U) :
    Γ ⊢[PRAAx] linearForm M x m i ≐
      GaussianRationalFubini.columnFirst incidenceGrid m U (pairT (pairT M i) x) := by
  refine Prf.eqTrans ?_ (GaussianRationalFubini.fubini _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] using [subst_pairT,subst_linearData]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (incidence_row _ _ _ _ _ (h.allOpen.wk.impE ha)).eqSymm.eqTrans
    (row_sum_at _ _ _ _).eqSymm

def bilinearData (M m x y : PTm n) := pairT (pairT M m) (pairT x y)
ipra_subst bilinearData

def bilinearGrid : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  qmul (entry (sndT b) (var 0)) (qmul (entry (fstT b) (var 1))
    (transposeWeight (fstT a) (sndT a) (var 0) (var 1)))

theorem bilinear_at (M m x y i u : PTm n) :
    Γ ⊢[PRAAx] inst3 bilinearGrid i u (bilinearData M m x y) ≐
      qmul (entry y i) (qmul (entry x u) (transposeWeight M m i u)) := by
  ipra_eval [bilinearGrid,bilinearData,subst_qmul,subst_entry,subst_transposeWeight]

theorem bilinear_row (M m x y i U : PTm n) (h : Γ ⊢[PRAAx] rowInRange M m i U) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row bilinearGrid i U (bilinearData M m x y) ≐
      qmul (entry y i) (linearForm M x m i) := by
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (linear_form_columns _ _ _ _ _ h).eqSymm)
  refine Prf.eqTrans ?_ (sum_multiply (GaussianRationalFubini.columnSumBody incidenceGrid) _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hu] using [subst_bilinearData,subst_pairT,subst_entry]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((bilinear_at _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm
  exact qmul_congr (.eqRefl _) ((incidence_column _ _ _ _ _).eqSymm.eqTrans
    (column_sum_at _ _ _ _).eqSymm)

theorem transpose_term (M m N U y u i : PTm n)
    (hu : Γ ⊢[PRAAx] lt u U) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 linearTerm i (linearData (sparseTranspose M m N U) y u) ≐
      qmul (transposeWeight M m i u) (entry y i) := by
  have e := sparse_transpose_at M m N U u i hu hi
  exact (linear_term_at _ _ _ _).eqTrans (qmul_congr e.sndE
    (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (.eqRefl _) e.fstE))

theorem bilinear_column (M m N U x y u : PTm n) (hu : Γ ⊢[PRAAx] lt u U) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column bilinearGrid u N (bilinearData M m x y) ≐
      qmul (entry x u) (linearForm (sparseTranspose M m N U) y N u) := by
  refine Prf.eqTrans ?_ (sum_multiply linearTerm _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hu] using [subst_bilinearData,subst_pairT,subst_entry,
    subst_sparseTranspose,subst_linearData]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((bilinear_at _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm
  exact (qmul_commutative _ _).eqTrans ((qmul_associative _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (transpose_term _ _ _ _ _ _ _ hu hi).eqSymm))

#print axioms incidence_column
#print axioms linear_form_columns
#print axioms bilinear_at
#print axioms bilinear_row
#print axioms transpose_term
#print axioms bilinear_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
