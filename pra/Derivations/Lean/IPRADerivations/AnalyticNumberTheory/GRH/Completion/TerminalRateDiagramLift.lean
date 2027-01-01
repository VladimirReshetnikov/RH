import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramProduct

/-! # Row factorials and degree at a single lift

All places in one class have the same rows. Compute the product and
sum for one place, then raise the product to the class size and multiply
the degree by that size. Neither depends on the harmonic mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open RationalLogarithmRate (productCost productCost_congr)
open TerminalGainArchChain (lifts pack subst_finalRank)
open TerminalGainArchDiagramPrograms (rows input read subst_input)
open TerminalGainArchJetRowFold (subst_data)
open TerminalGainArchRowReserve (finalRank)
open private atLift at_lift at_place lift_cost from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowFactor (e h : Bool) (k r a b w j : PTm n) :=
  ap2 (prodF (fact (rows e h))) (finalRank k j r) (pairT zero (pairT j (input k r a b w)))

def rowDegree (e h : Bool) (k r a b w j : PTm n) :=
  ap2 (sumF (rows e h)) (finalRank k j r) (pairT zero (pairT j (input k r a b w)))

ipra_subst rowFactor [subst_finalRank,subst_input,subst_ap2]
ipra_subst rowDegree [subst_finalRank,subst_input,subst_ap2]

private theorem same_row (e h : Bool) (k r a b w j τ i : PTm n) :
    let y := pairT j (input k r a b w)
    Γ ⊢[PRAAx] inst2 (rows e h) i (pairT τ y) ≐ inst2 (rows e h) i (pairT zero y) :=
  (read e h i τ j k r a b w).eqTrans (read e h i zero j k r a b w).eqSymm

private theorem factorial_power (e h : Bool) (H k r a b w j : PTm n) :
    Γ ⊢[PRAAx] inst2 (atLift (rows e h)) j (pairT H (input k r a b w)) ≐
      pw (rowFactor e h k r a b w j) H := by
  refine (at_lift (rows e h) j H k r a b w).eqTrans ?_
  apply prod_const_of
  ipra_enter [_hτ] using [subst_finalRank,subst_input,subst_rowFactor]
  refine (at_place (rows e h) _ _ _).eqTrans ?_
  unfold rowFactor
  apply prod_congr_bounded
  ipra_enter [_hi] using [subst_finalRank,subst_input]
  simp only [inst2,fact,subst_ap2,PTm.subst_zero]
  exact congrAp2 factF (same_row e h _ _ _ _ _ _ _ _) (.eqRefl _)

private theorem box_count (e h : Bool) (H k r a b w j M L : PTm n) :
    Γ ⊢[PRAAx] inst2 (lifts (rows e h)) j (pack H k r M L zero one (input k r a b w)) ≐
      H*rowDegree e h k r a b w j := by
  refine (TerminalGainArchChain.read (rows e h) j H k r M L zero one _).eqTrans ?_
  apply LeanProofs.IPRA.SumTactics.sum_const_of
  ipra_enter [_hτ] using [TerminalGainArchLiftFold.subst_pack,subst_finalRank,subst_input,subst_rowDegree]
  refine (TerminalGainArchLiftFold.read (rows e h) _ _ _ _ zero one _).eqTrans ?_
  unfold TerminalGainArchLiftFold.term rowDegree
  apply sum_congr_bounded
  ipra_enter [_hi] using [subst_data,subst_finalRank,subst_input]
  exact (length_at (rows e h) _ _ _ _).eqTrans (same_row e h _ _ _ _ _ _ _ _)

/-- One lift over H places of a given type, with the row factorials
and box count expressed using just the diagram of that type. -/
theorem class_cost (e h : Bool) (m H k r a b w j M L E V : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (ok : Γ ⊢[PRAAx] guards m k r a b w)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) (hj : Γ ⊢[PRAAx] le j m) :
    let y := input k r a b w
    let f := lifts (rows e h)
    Γ ⊢[PRAAx] productCost (pw (rowFactor e h k r a b w j) H)
      (inst2 f j (pack H k r M L E V y))
      (inst2 f j (pack H k r M L one zero y))
      (H*rowDegree e h k r a b w j) E V M (fact L) (H*finalRank k m r) :=
  productCost_congr (factorial_power e h H k r a b w j) (.eqRefl _) (.eqRefl _)
    (box_count e h H k r a b w j M L) (lift_cost e h m H k r a b w j M L E V hm ok fit hj)

#print axioms same_row
#print axioms factorial_power
#print axioms box_count
#print axioms class_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
