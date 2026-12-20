import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionActions

/-! Use the ordinary substitution coefficients for both comparisons. Only the derivative action carries the multi-index factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalRateAccount (item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative)
open RationalFiniteFubini (column)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalSumConstants (multiply_one_right)
open TerminalJetDivisibility (coefficient)
open TerminalJetChain (first second)
open TerminalFillingTraceLabelCounts (degreeCounts)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def ordinaryAccuracy (Ω : Set (Fm PTm 1)) (P b l S V r : PTm 1)
    (A : PTm 2) (s : PTm 1) (Z : PTm 3) (J c : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    agreesAt a.p (succ P)
      (multiply (natCode c) (a.retainedCoefficient P b l A s (traceHeightSum V r r) j))
      (column (first (slotScalar b S V r) Z) j (slotTerms b S V r) (var 0)) ∈ Ω

theorem ordinary_to_retained (P b l S V r : PTm 1)
    (A : PTm 2) (s : PTm 1) (Z : PTm 3) (J c : PTm 1)
    (h : a.ordinaryAccuracy (theory M x) P b l S V r A s Z J c) :
    a.retainedAccuracy (theory M x) P b l S V r A s (dividedMatrix a.Q b V r Z) J c := by
  intro j hj
  have ctx := ipra_uses [h j hj]
  exact of_derivation ctx (agree_congr (.eqRefl _)
    (divided_column a.Q b S V r Z j _ _).eqSymm (item ctx 0))

def ordinaryAction (D I : PTm 1) (Ω : Set (Fm PTm 1)) (b S V r P : PTm 1)
    (F : PTm 2) (Z : PTm 3) (J : PTm 1) : Prop :=
  let d := traceHeightSum V r r
  let U := slotCount a.Q b
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ GaussianRationalHorner.qzero) ∉ Ω →
    (TerminalFillingKronecker.totalDegree (degreeCounts (succ d) i U) U ≐ d) ∈ Ω →
    ∃ t : PTm 1, a.poweredCoefficient D I Ω P t ∧
      (RationalFiniteFubini.row (second F Z) i J (var 0) ≐
        multiply (natCode (inst2 (slotFactor a.Q b V r) i (var 0))) t) ∈ Ω

theorem ordinary_to_powered (D I b S V r P : PTm 1) (F : PTm 2) (Z : PTm 3) (J : PTm 1)
    (h : a.ordinaryAction D I (theory M x) b S V r P F Z J) :
    a.poweredAction D I (theory M x) b S V r P F (dividedMatrix a.Q b V r Z) J := by
  intro i hi live degree
  obtain ⟨t,⟨L,T,rows,eq⟩,value⟩ := h i hi live degree
  refine ⟨L,T,rows,?_⟩
  have ctx := ipra_uses [value, eq]
  apply of_derivation ctx
  refine (divided_row a.Q b V r Z F i J (var 0)).eqTrans
    ((multiply_congr (.eqRefl _) ((item ctx 0).eqTrans
      (multiply_congr (.eqRefl _) (item ctx 1)))).eqTrans ?_)
  refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
  have pos := slot_factor_positive (Γ := []) a.Q b V r i (var 0 : PTm 1)
  exact (multiply_congr ((multiply_commutative _ _).eqTrans (inverse_nat _ pos.wk.wk))
    (.eqRefl _)).eqTrans ((multiply_commutative _ _).eqTrans
      (multiply_one_right _ (RationalFiniteSum.sum_well_formed _ _ _)))

#print axioms ordinary_to_retained
#print axioms ordinary_to_powered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
