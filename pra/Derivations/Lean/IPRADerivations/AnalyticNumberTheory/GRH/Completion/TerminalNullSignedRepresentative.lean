import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedResidueModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedEstimate

/-! Signed representatives of the twisted product coordinates may vary
independently at valid words. The exact sums then agree at the modulus
of the required jet comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

export LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (sum_congruence_model)

namespace FamilyNetwork

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open LeanProofs.IPRA.Analysis
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def readsProducts (Ω : Set (Fm PTm 1)) (H b l : PTm 1) (f : ZB) (y : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i a.words ∈ Ω → tupleFits a.Q a.base a.records i ∈ Ω →
    dvd (pw a.p (succ H)) (zabs (ZT.ofNat (twistEntry a.p a.degree a.S (succ H) a.Q
      (a.commonFactor (succ H) b) (a.factors (succ H)) l i) - f.val i y)) ∈ Ω

def liftedSchur (R : PTm 1) (f : ZB) (y : PTm 1) :=
  liftedCoordinate f a.words (clearedWords a.Q a.base a.records R) y

theorem lifted_schur_agrees (hp : prime a.p ∈ theory M x)
    (H b R l : PTm 1) (f : ZB) (y : PTm 1)
    (read : a.readsProducts (theory M x) H b l f y) :
    dvd (pw a.p (succ H))
      (zabs (a.signedSchur (succ H) b R l - a.liftedSchur R f y)) ∈ theory M x := by
  have hq := of_derivation (ipra_uses [hp]) (pw_one_le (le_trans Common.one_le_two Prf.hyp0.andE₁) (succ H))
  unfold signedSchur liftedSchur liftedCoordinate exactTwistSum exactCoordinate
  refine sum_congruence_model _ _ _ _ _ _ hq ?_
  intro i hi
  have row : (tupleFits a.Q a.base a.records i ⟶
      dvd (pw a.p (succ H)) (zabs (ZT.ofNat (twistEntry a.p a.degree a.S (succ H) a.Q
        (a.commonFactor (succ H) b) (a.factors (succ H)) l i) - f.val i y))) ∈ theory M x := read i hi
  have use := ipra_uses [hi, hq, row]
  exact of_derivation use (row_lift_difference f a.Q a.base a.records (clearRow R a.words)
    y i _ a.p a.degree a.S (succ H) (a.commonFactor (succ H) b) (a.factors (succ H)) l
    (item use 1) (item use 0) (item use 2))

#print axioms lifted_schur_agrees

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
