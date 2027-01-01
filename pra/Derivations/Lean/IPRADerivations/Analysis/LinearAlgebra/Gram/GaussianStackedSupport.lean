import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianStackedNorm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightMapSupport

/-! # Support of a column in a stack of matrix products

A nonzero entry in one output block comes from the same column
of the corresponding input block. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortNorm (stackedRows stacked_row_at)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode recode_congr)

theorem nonzero_stacked {M : PRAModel} {z : M.V} {F X c b N k h l j : PTm 1}
    (hh : lt h c ∈ theory M z) (hl : lt l b ∈ theory M z) (hj : lt j k ∈ theory M z)
    (nz : neg (recode (cell (stackedRows F X c b N k) (b*h+l) j) ≐ qzero) ∈ theory M z) :
    ∃ a, lt a N ∈ theory M z ∧ neg (recode (cell (entry X h) a j) ≐ qzero) ∈ theory M z := by
  apply nonzero_right_factor (A := F) hl hj
  ipra_derive [hh,hl,hj,nz]
  have hb := le_trans (Common.one_le_succ _) hl
  have read := stacked_row_at F X c b N k h l j hb hh hl hj
  exact .impI (nz.wk.impE ((recode_congr read.wk).eqTrans .hyp0))

#print axioms nonzero_stacked

end LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank
