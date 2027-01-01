import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianStackedSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSide

/-! # Reading a nonzero primary coordinate before filling

A nonzero entry in the selected part of the reference matrix detects
a nonzero group sum at some coordinate of the same class and column. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorSide

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open GaussianRationalRightMapRank (nonzero_stacked)
open GaussianRationalSyntheticDivision (qzero_canonical)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open RationalArithmetic (select_one)
open TerminalGeneratorCoordinate (projected)
open TerminalGeneratorReference (at_reference referenceClasses)

theorem nonzero_selected {M : PRAModel} {z : M.V} {F P m i c b N k G X r h l j : PTm 1}
    (hh : lt h c ∈ theory M z) (hl : lt l b ∈ theory M z) (hj : lt j k ∈ theory M z)
    (sel : lt j r ∈ theory M z)
    (nz : neg (recode (cell (reference F P m i c b N k G X r) (b*h+l) j) ≐ qzero) ∈ theory M z) :
    ∃ a, lt a N ∈ theory M z ∧ neg (projected (cell P h j) m i a G X ≐ qzero) ∈ theory M z := by
  obtain ⟨a,ha,live⟩ := nonzero_stacked (X := referenceClasses P m i c N k G X r)
    (F := RationalRowSpanGaussianEmbedding.matrix F b N) hh hl hj nz
  refine ⟨a,ha,?_⟩
  ipra_derive [hh,ha,hj,sel,live]
  have e := (at_reference P m i c N k G X r h a j hh ha hj).eqTrans
    (select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt j r sel)))
  exact .impI (live.wk.impE ((recode_congr (e.wk.eqTrans .hyp0)).eqTrans
    (recode_eq _ qzero_canonical)))

#print axioms nonzero_selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorSide
