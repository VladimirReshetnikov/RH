import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBasisTable

/-! Apply the adjoint identity twice. This changes basis after
differentiation on the row side and before evaluation on the column side. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalIntegerNormalization (normalize)
open TerminalJetChain (pushes pulls covariant adjoint adjoint_scale value_eq)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalSupMetric (rowDenominator)

variable {Γ : List (Fm PTm 1)}

def changeJets (B K : PTm 3) (F : PTm 2) (W L J : PTm 1) :=
  actionTable (applyRows F K J) B W L

variable (a : FamilyNetwork 1)

def changeWeights (B K : PTm 3) (L : PTm 1) (f : ZB) (y : PTm 1) :=
  columnAction (a.schurPolynomial B f y) K L

theorem transpose_twice (F : PTm 2) (B K : PTm 3) (L J : PTm 1) (f : ZB) (y : PTm 1) :
    Γ ⊢[PRAAx] a.rationalSchur (changeJets B K F a.words L J) f y ≐
      TerminalJetChain.pairing (changeWeights a B K L f y) F J (var 0) := by
  refine (transpose_basis a (applyRows F K J) B L f y).eqTrans ?_
  have step := TerminalJetChain.adjoint (Γ := Γ) (a.schurPolynomial B f y) F K
    (applyRows F K J) (changeWeights a B K L f y) (inst1 L (var 0 : PTm 1))
    (inst1 J (var 0 : PTm 1)) (var 0)
    (apply_rows_pulls _ _ _ _ _) (column_action_pushes _ _ _ _ _)
  simp only [slot_inst] at step
  exact step

#print axioms transpose_twice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
