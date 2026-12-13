import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedEstimate

/-! Signed representatives of the twisted product coordinates may vary
independently at valid words. The exact sums then agree at the modulus
of the required jet comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weightedCoordinate
  coordinateBody coordinate_body_at)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_mul')
open RationalSupMetric (denominatorOf)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalSupMetric (rowDenominator)
open TerminalModelInstances (all_iff)
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open private dvd_zabs_add from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def readsProducts (Ω : Set (Fm PTm 1)) (H b l : PTm 1) (f : ZB) (y : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i a.words ∈ Ω → tupleFits a.Q a.base a.records i ∈ Ω →
    dvd (pw a.p (succ H)) (zabs (ZT.ofNat (twistEntry a.p a.degree a.S (succ H) a.Q
      (a.commonFactor (succ H) b) (a.factors (succ H)) l i) - f.val i y)) ∈ Ω

def liftedSchur (R : PTm 1) (f : ZB) (y : PTm 1) :=
  liftedCoordinate f a.words (clearedWords a.Q a.base a.records R) y

theorem lifted_schur_agrees (gen : Generated M x) (hp : prime a.p ∈ theory M x)
    (H b R l : PTm 1) (f : ZB) (y : PTm 1)
    (read : a.readsProducts (theory M x) H b l f y) :
    dvd (pw a.p (succ H))
      (zabs (a.signedSchur (succ H) b R l - a.liftedSchur R f y)) ∈ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp nil
  have hq := close (maximal M x) ctx (pw_one_le (le_trans Common.one_le_two (item ctx 0).andE₁) (succ H))
  unfold signedSchur liftedSchur liftedCoordinate exactTwistSum exactCoordinate
  refine sum_congruence_model gen _ _ _ _ _ _ hq ?_
  intro i hi
  have row : (tupleFits a.Q a.base a.records i ⟶
      dvd (pw a.p (succ H)) (zabs (ZT.ofNat (twistEntry a.p a.degree a.S (succ H) a.Q
        (a.commonFactor (succ H) b) (a.factors (succ H)) l i) - f.val i y))) ∈ theory M x := read i hi
  have use := prepend hi (prepend hq (prepend row nil))
  exact close (maximal M x) use (row_lift_difference f a.Q a.base a.records (clearRow R a.words)
    y i _ a.p a.degree a.S (succ H) (a.commonFactor (succ H) b) (a.factors (succ H)) l
    (item use 1) (item use 0) (item use 2))

#print axioms lifted_schur_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
