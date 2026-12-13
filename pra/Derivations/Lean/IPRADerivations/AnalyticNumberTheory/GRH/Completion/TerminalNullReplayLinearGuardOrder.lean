import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardCancel

/-! A row of total degree d needs exactly the common order minus the valuation of its multinomial coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Valuation (val)
open TerminalJetDivisibility (coefficient)
open VectorJet (rowVector factors fixedRow)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector)
open Products (fact)
open TerminalJetDivisibility (factorial_terms_at exponents_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplicity (d N i : PTm n) :=
  multinomial (degreeCounts (succ d) i N) N
ipra_subst multiplicity [TerminalFillingTraceLabelCounts.subst_degreeCounts,subst_multinomial]

def commonOrder (p d J : PTm 1) (T : PTm 2) :=
  guardDigits p T J + val p (fact d)

theorem factor_order {Δ : List (Fm PTm 1)} (p Q b V r i J : PTm 1) (T : PTm 2)
    (hp : Δ ⊢[PRAAx] prime p) :
    let d := traceHeightSum V r r
    let N := slotCount Q b
    let k := guardDigits p T J + val p (inst2 (slotFactor Q b V r) i (var 0))
    (Δ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d) →
      (Δ ⊢[PRAAx] commonOrder p d J T ≐ k + val p (multiplicity d N i)) := by
  intro d N k degree
  unfold k slotFactor
  rw [factorial_terms_at,exponents_at]
  simp only [slot_inst]
  have price := (ValuationMul.val_congr p (congrAp2 factF degree.eqSymm (.eqRefl zero))).eqTrans
    (multinomial_valuation _ _ _ hp)
  exact (congrAdd (.eqRefl _) price).eqTrans (add_assoc _ _ _).eqSymm

theorem cancel_multiplicity {Δ : List (Fm PTm 1)} (p F Q b V r i J : PTm 1)
    (T : PTm 2) (B : PTm 3) (hp : Δ ⊢[PRAAx] prime p) :
    let d := traceHeightSum V r r
    let N := slotCount Q b
    let k := guardDigits p T J + val p (inst2 (slotFactor Q b V r) i (var 0))
    let K := commonOrder p d J T
    (Δ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d) →
    (Δ ⊢[PRAAx] scalarVector (pw p K) F (multiplicity d N i) (rowVector p K F T B J i) ≐
      sequence zero F zero) →
      (Δ ⊢[PRAAx] rowVector p k F T B J i ≐ sequence zero F zero) := by
  intro d N k K degree z
  exact cancel_row _ _ _ _ _ _ _ T B hp (multinomial_positive _ _)
    (factor_order p Q b V r i J T hp degree) z

#print axioms factor_order
#print axioms cancel_multiplicity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
