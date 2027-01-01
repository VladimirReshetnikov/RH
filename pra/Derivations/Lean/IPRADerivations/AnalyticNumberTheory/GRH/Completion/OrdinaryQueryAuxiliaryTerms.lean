import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryResponses

/-! # Contributions from supplementary polynomials

At a direct column the program multiplies the sample by the marked
group coefficient. A constant polynomial therefore gives exactly the
same rational product at every generator label. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 60000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
open PrincipalSlots (groupSize markedWeight markedParameter)
open RationalConstantEvaluation (constantRow constant_value)
open RationalGaussianEmbedding (embed)
open RationalProjectedEnergy.Regular (scaledCoefficient)
open TerminalCoefficientColumn (column_at direct_packet)
open TerminalGeneratorCoordinate (directTerm)
open TerminalGeneratorProjection (target subst_target constant_target_at)
open TerminalGeneratorReadback (value)
open TerminalLatticeCyclic (scale scale_positive)
open TerminalLatticeSample (samples unscaled)
open TerminalLatticeSource (observed)
open TerminalTraceGram renaming Data → TraceData

variable {Γ : List (Fm PTm 1)} (a : TranslatedTable) (x : PTm 1) (d : TraceData 1)
    (r F μ h j τ l i : PTm 1)
    (hh : Γ ⊢[PRAAx] lt h d.classes) (hj : Γ ⊢[PRAAx] lt j d.columns)
    (ha : Γ ⊢[PRAAx] le r j) (ht : Γ ⊢[PRAAx] lt τ (groupSize x))
    (hi : Γ ⊢[PRAAx] lt i d.degree)

include hh hj ha ht hi

theorem auxiliary_term (H : PTm 1)
    (read : Γ ⊢[PRAAx] cell (cell a.responses h j) τ l ≐ samples F H d.degree μ) :
    let C := scaledCoefficient markedWeight (groupSize x) τ (inst1 markedParameter x)
    let z := entry (observed F d.degree μ) i
    Γ ⊢[PRAAx] directTerm (cell (a.packets x d r) h j) d.degree i l τ ≐
      qmul (value H d.degree z) (embed C) := by
  intro C z
  let S := GaussianRationalFiberVandermonde.table (var 2) d.classes d.columns a.weights
  have u := direct_packet markedWeight a.responses S d.degree (groupSize x)
    (inst1 markedParameter x) hh hj ha
  have response := (cell_congr u.fstE (.eqRefl τ) (.eqRefl l)).eqTrans read
  have weight := (cell_congr u.sndE (.eqRefl τ) (.eqRefl zero)).eqTrans
    (column_at markedWeight d.degree (inst1 markedParameter x) ht)
  refine qmul_congr ?_ ?_
  · ipra_rw [response] using [subst_target]
    exact unscaled _ _ _ _ _ (scale_positive F H d.degree) hi
  · ipra_rw [weight] using [subst_target]
    exact constant_target_at _ _ _ hi

theorem auxiliary_constant (v : PTm 1)
    (read : Γ ⊢[PRAAx] cell (cell a.responses h j) τ l ≐ samples F (constantRow v d.degree) d.degree μ) :
    let C := scaledCoefficient markedWeight (groupSize x) τ (inst1 markedParameter x)
    Γ ⊢[PRAAx] directTerm (cell (a.packets x d r) h j) d.degree i l τ ≐ qmul (embed v) (embed C) :=
  (a.auxiliary_term x d r F μ h j τ l i hh hj ha ht hi _ read).eqTrans
    (qmul_congr (constant_value v d.degree _ (le_trans (Common.one_le_succ i) hi)) (.eqRefl _))

#print axioms auxiliary_term
#print axioms auxiliary_constant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
