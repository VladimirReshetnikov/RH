import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendJets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendScale

/-! Apply a jet to the weighted matrix and extract the common slot factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open GaussianRationalFubini (row_entry column_entry rowBody columnBody)
open TerminalJetChain (first second first_at second_at sum_eq)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at fubini)
open TerminalJetChain (tensor row_value column_value)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSource (table subst_table fixed subst_fixed context weights family width sites targets addressed)
open MinorAxis (setup)
open MonomialValue (matrixCell subst_matrixCell)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open ImageReadout (inputs scales)
open MinorSubst (volume directionKernel subst_directionKernel pullbackEntry subst_pullbackEntry
  pullbackTerms pullback_terms_at sourcePullback direction_row_jet)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (exponents_at factorial_terms_at)
open GaussianRationalSyntheticBounds (natCode)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem row_identity (g : Generated M x) (T D G C m Q b V r i : PTm 1)
    (Z W F : PTm 2) (J L : PTm 1) :
    let d := traceHeightSum V r r
    let N := slotCount Q b
    let B := sampled T D Q G C m b d Z
    let Y := jets T D G C m Q b d i Z F J
    let A := jetFunctional d (volume Q b m) F
    (totalDegree (degreeCounts (succ d) i N) N ≐ d) ∈ theory M x →
    (RationalFiniteFubini.row (second A (matrix B W L)) i J (var 0) ≐
      multiply (natCode (inst2 (slotFactor Q b V r) i (var 0)))
        (sum (blendBody W Y) L (var 0))) ∈ theory M x := by
  intro d N B Y A degree
  refine row_match g _ _ _ _ _ _ _ _ ?_
  intro t _ht
  let z := inst2 Z t (var 0 : PTm 1)
  let U := table T D z Q
  have h := sample_row g B (MonomialValue.matrix U G C m Q b d) A i t J (fun j _ =>
    close (maximal M x) (by simp [Uses] : Uses (theory M x) [])
      (sampled_at T D Q G C m b d Z i j t))
  have ctx := prepend degree (prepend h (by simp [Uses] : Uses (theory M x) []))
  apply close (maximal M x) ctx
  have read := MonomialValue.matrix_row U G C m Q b d i A J (var 0 : PTm 1)
    (by
      simp only [slot_inst]
      exact item ctx 0)
  simp only [slot_inst] at read
  refine (item ctx 1).eqTrans (read.eqTrans ?_)
  unfold slotFactor
  rw [factorial_terms_at,exponents_at]
  simp only [slot_inst]
  exact (direction_row_jet U G C m Q b d i F J (item ctx 0)).eqTrans
    (multiply_congr (.eqRefl _) (jets_at T D G C m Q b d i Z F J t).eqSymm)

#print axioms row_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
