import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionProjected
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.AgreementModels

/-! Reduce the weighted comparison to the real parts of the projected
coefficients by checking the bounded rational agreements at any model point. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)
open RationalPrimeDivisibility (agreesAt_QF)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalIntegerNormalization (normalize)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem projected_real (H b l : PTm 1) (K : PTm 3) (j : PTm 1) :
    (inst2 (changeWeights a a.pivotMatrix K a.fullWords (a.projectedLift H b l) (var 0))
      j (var 0) ≐ fstT (a.projectedCoefficient H b l K j)) ∈ theory M x := by
  apply of_derivation (ipra_uses [a.projected_coefficient_at (M := M) (x := x) H b l K j])
  refine Prf.eqTrans ?_ (congrFst Prf.hyp0)
  unfold changeWeights
  rw [column_action_at,slot_inst]
  exact (RationalNormalForm.normalize_fixed_point _ (RationalFiniteSum.sum_well_formed _ _ _)).eqSymm.eqTrans
    (fst_pair _ _).eqSymm

def weightedAccuracy (Ω : Set (Fm PTm 1)) (H P b l S V r : PTm 1) (K Z : PTm 3)
    (F : PTm 2) (J c : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    agreesAt a.p (succ H)
      (multiply (multiply (normalize (ZT.ofNat c) one) (fstT (a.projectedCoefficient P b l K j)))
        (inst2 F j (var 0)))
      (multiply (inst2 F j (var 0))
        (RationalFiniteFubini.column (TerminalJetChain.first (slotPolynomial a.Q b S V r) Z)
          j (slotTerms b S V r) (var 0))) ∈ Ω

theorem weight_errors (H P b l S V r : PTm 1) (K Z : PTm 3)
    (F : PTm 2) (J c : PTm 1)
    (h : a.weightedAccuracy (theory M x) H P b l S V r K Z F J c) :
    closeColumns (slotPolynomial a.Q b S V r) F Z
      (changeWeights a a.pivotMatrix K a.fullWords (a.projectedLift P b l) (var 0))
      (slotTerms b S V r) J (var 0) (normalize (ZT.ofNat c) one) a.p (succ H) ∈ theory M x := by
  unfold closeColumns
  refine bounded M x _ (agreesAt_QF _ _ _ _) J ?_
  simp only [subst_agreesAt, subst_inst2, subst_multiply, RationalFiniteFubini.subst_column,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
  intro j hj
  have e := a.projected_real (M := M) (x := x) P b l K j
  exact of_derivation (ipra_uses [e, h j hj]) (agree_congr
    (multiply_congr (multiply_congr (.eqRefl _) Prf.hyp0.eqSymm) (.eqRefl _))
    (.eqRefl _) Prf.hyp1)

#print axioms projected_real
#print axioms weight_errors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
