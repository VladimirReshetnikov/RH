import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSide
import IPRADerivations.Foundations.GeneratedModels.EnterTactic

/-! A selected column of the filled reference table depends only on the
projected coordinates in its class, even when the two widths differ. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorSide

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianColumnTransfer (agrees mapped)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArithmetic (select_one)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalGeneratorCoordinate (projected)
open TerminalGeneratorReference (referenceClasses at_reference)
open TerminalSourceShortNorm (stacked_row_at)

theorem selected_reading {M : PRAModel} {z : M.V} (F P P' m i N G X : PTm 1)
    {c b k k' r h l j : PTm 1} (gen : Generated M z)
    (hh : lt h c ∈ theory M z) (hl : lt l b ∈ theory M z)
    (hj : lt j k ∈ theory M z) (hj' : lt j k' ∈ theory M z) (sel : lt j r ∈ theory M z)
    (read : ∀ a, lt a N ∈ theory M z →
      (projected (cell P h j) m i a G X ≐ projected (cell P' h j) m i a G X) ∈ theory M z) :
    (cell (reference F P m i c b N k G X r) (b*h+l) j ≐
      cell (reference F P' m i c b N k' G X r) (b*h+l) j) ∈ theory M z := by
  let U := referenceClasses P m i c N k G X r
  let V := referenceClasses P' m i c N k' G X r
  have col : agrees (entry U h) (entry V h) N j j ∈ theory M z := by
    unfold agrees
    ipra_model_enter gen [a,ha] using [Fm.subst_eq,subst_cell]
    ipra_derive [hh,hj,hj',sel,ha,e := read a ha]
    have flag := Common.sg_of_one_le (Common.one_le_monus_of_lt j r sel)
    have left := (at_reference P m i c N k G X r h a j hh ha hj).eqTrans (select_one _ _ _ flag)
    have right := (at_reference P' m i c N k' G X r h a j hh ha hj').eqTrans (select_one _ _ _ flag)
    exact left.eqTrans (e.eqTrans right.eqSymm)
  ipra_derive [hh,hl,hj,hj',col]
  have hb := le_trans (Common.one_le_succ l) hl
  let A := matrix F b N
  have rows := mapped (b := b) A col hj hj'
  ipra_specialize rows at l as atRow with [hl] using [agrees]
  exact (stacked_row_at A U c b N k h l j hb hh hl hj).eqTrans
    (atRow.eqTrans (stacked_row_at A V c b N k' h l j hb hh hl hj').eqSymm)

#print axioms selected_reading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorSide
