import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDigitList
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGridExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyBoundary

/-! Read one ordered edge and power pair directly from the two list codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open TerminalFillingKronecker (labelRange subst_labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem xi_digit_factor (p d Q b m E T B Λ q F r L J A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] lt A (pw r L)) (hi : Γ ⊢[PRAAx] lt i L) :
    let U := volume Q b m
    let x := xiWordData p d Q b m E T Λ q F r
    let a := entry (digitRows r L A) i
    let j := entry (digitRows d L J) i
    let H := poweredGammaWords p d Q b m (entry T a) (entry E a) j
    let Z := entry (entry Λ a) j
    Γ ⊢[PRAAx] inst2 (choiceBody (FiniteSeries.rowChoice xiEdgeBody)) i
        (choiceData r A (rowChoiceData d U q F d J x)) ≐
      degreeList d U q F H Z (couplingDegree p (entry E a) j) := by
  intro U x a j H Z
  have site := (route_at _ _ _ _ _ perm (selected_edge_lt _ _ _ _ (list_labels _ _ _ ha) hi)).andE₁
  refine (xi_factor_at _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (degree_list_atom p d Q b m (entry T a) (entry B a) (entry E a) j q F Z hp site hq)
  dsimp only [Z,a,j]
  ipra_rw [digit_rows_at r A hi,digit_rows_at d J hi] using [subst_wordTable,subst_couplingAtom,subst_entry]

#print axioms xi_digit_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
