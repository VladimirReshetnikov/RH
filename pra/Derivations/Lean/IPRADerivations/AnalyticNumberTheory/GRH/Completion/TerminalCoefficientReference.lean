import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientSum

/-! # The reference matrix for a common group coefficient column

Each selected entry is a projected sum of translated support values.
Each auxiliary entry is a projected sum of direct observations. Both
formulas use the actual cell of the class matrix at the given label. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArithmetic (select_one select_zero)
open TerminalGeneratorProjection (target)
open TerminalGeneratorReference (referenceClasses at_reference subst_reference)

variable {M : PRAModel} {z : M.V} {h u j b i m r d l : PTm 1}

def classValue (A m i u d b N X r h l j : PTm 1) :=
  cell (entry (referenceClasses A m i u d b N X r) h) l j

theorem selected_value (c F : PTm 2) (W : PTm 3) (R S N y w k a X : PTm 1)
    (hi : lt i m ∈ theory M z) (hh : lt h u ∈ theory M z) (hl : lt l d ∈ theory M z)
    (hr : le r b ∈ theory M z) (hj : lt j r ∈ theory M z)
    (read : ∀ t, lt t N ∈ theory M z →
      (TerminalGeneratorTranslate.sum (packet c (cell R h j) (cell S h j) m N w) m i t l X ≐
        inst3 W (inst2 F t y) k a) ∈ theory M z) :
    let A := packets c R S m N w u b r
    (classValue A m i u d b N X r h l j ≐ labelPair c F W N y w k a) ∈ theory M z := by
  intro A
  ipra_derive [hh,hl,hr,hj,
    p := projected_labels c F W (cell R h j) (cell S h j) N y w k a l X hi read]
  refine (at_reference A m i u d b N X r h l j hh hl (le_trans hj hr)).eqTrans ?_
  dsimp only [A]
  ipra_rw [selected_packet c R S m N w hh hr hj] using [subst_reference]
  exact (select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt j r hj))).eqTrans p

theorem direct_value (c F : PTm 2) (W : PTm 3) (R S N y w k a X : PTm 1)
    (hi : lt i m ∈ theory M z) (hh : lt h u ∈ theory M z) (hl : lt l d ∈ theory M z)
    (hj : lt j b ∈ theory M z) (hr : le r j ∈ theory M z)
    (read : ∀ t, lt t N ∈ theory M z →
      (target (cell (cell R h j) t l) m i ≐ inst3 W (inst2 F t y) k a) ∈ theory M z) :
    let A := packets c R S m N w u b r
    (classValue A m i u d b N X r h l j ≐ labelPair c F W N y w k a) ∈ theory M z := by
  intro A
  ipra_derive [hh,hl,hj,hr,p := direct_labels c F W (cell R h j) N y w k a l hi read]
  refine (at_reference A m i u d b N X r h l j hh hl hj).eqTrans ?_
  dsimp only [A]
  ipra_rw [direct_packet c R S m N w hh hj hr] using [subst_reference]
  exact (select_zero _ _ _ ((Common.congrSg hr).eqTrans Signum.sg_zero)).eqTrans p

#print axioms selected_value
#print axioms direct_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
