import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendJets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendScale

/-! Apply a jet to the weighted matrix and extract the common slot factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalFiniteSum (sum)
open TerminalJetChain (second)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open MinorSource (table)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open MinorSubst (volume directionKernel subst_directionKernel pullbackEntry subst_pullbackEntry
  pullbackTerms pullback_terms_at sourcePullback direction_row_jet)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (exponents_at factorial_terms_at)
open GaussianRationalSyntheticBounds (natCode)

variable {M : PRAModel} {x : M.V}

theorem row_identity (T D G C m Q b V r i : PTm 1)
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
  refine row_match _ _ _ _ _ _ _ _ ?_
  intro t _ht
  let z := inst2 Z t (var 0 : PTm 1)
  let U := table T D z Q
  have h := sample_row (M := M) (x := x) B (MonomialValue.matrix U G C m Q b d) A i t J (fun j _ =>
    of_derivation .nil
      (sampled_at T D Q G C m b d Z i j t))
  have ctx := ipra_uses [degree, h]
  refine of_derivation ctx ?_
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
