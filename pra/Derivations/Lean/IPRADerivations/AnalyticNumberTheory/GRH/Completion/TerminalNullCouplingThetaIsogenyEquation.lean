import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterQuotient
import IPRADerivations.Algebra.FiniteSeries.JetDilationEvaluation
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # Rescaled isogeny equation before division by powers of p

Write the rescaled endomorphism as P times the identity minus P E.
The integral series A has linear term p and solves
P A = P E(A) + A(P z). No coefficient of A has been divided yet. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def isogenyEquation (q p D R S d P A E : PTm n) :=
  let N := succ d
  jetScale q D N one A ≐ A ⋏
    jetVanish q D N A one ⋏
    entry A one ≐ scalarVector q D p (unit (monicPacket q D R S)) ⋏
    jetVanish q D N E two ⋏
    jetAct q D R S N P A ≐ jetAdd q D N
      (jetAct q D R S N P (evalJet q D R S d N A E))
      (jetRescale q D R S N P A)
ipra_subst isogenyEquation [subst_jetScale,subst_jetVanish,subst_entry,subst_scalarVector,
  subst_unit,subst_monicPacket,subst_jetAct,subst_jetAdd,subst_evalJet,subst_jetRescale]

theorem isogeny_at (q p D R S d P A E j : PTm n)
    (eq : Γ ⊢[PRAAx] isogenyEquation q p D R S d P A E)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    let mul := monicMul q D R S
    Γ ⊢[PRAAx] mul P (entry A j) ≐
      sumVector q D (mul P (entry (evalJet q D R S d (succ d) A E) j))
        (mul (monicPower q D R S P j) (entry A j)) := by
  have row := entry_congr eq.andE₂.andE₂.andE₂.andE₂ (.eqRefl j)
  refine (jet_act_at _ _ _ _ _ _ _ _ hj).eqSymm.eqTrans (row.eqTrans ?_)
  exact (jet_add_at _ _ _ _ _ _ hj).eqTrans
    (sum_congr _ _ (jet_act_at _ _ _ _ _ _ _ _ hj) (jet_rescale_at _ _ _ _ _ _ _ _ hj))

theorem isogeny_normal (q p D R S d P A E j : PTm n)
    (eq : Γ ⊢[PRAAx] isogenyEquation q p D R S d P A E)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] scalarVector q D one (entry A j) ≐ entry A j :=
  (jet_scale_at _ _ _ _ _ _ hj).eqSymm.eqTrans (entry_congr eq.andE₁ (.eqRefl j))

theorem isogeny_initial (p d D R S P A E j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (small : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] vectorMultiple D (pw p j) (entry A j) := by
  let q := pw p (d+d)
  have room := le_trans (Common.le_of_lt_succ hj) (le_add_right d d)
  ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ small)) as [early,last] with [hp,eq,hj,room]
  · have zero' := jet_vanish_at _ _ _ _ _ _ eq.andE₂.andE₁ hj early
    have put : _ ⊢[PRAAx] entry A j ≐ scalarVector q D (pw p j) (digitRows q D zero) :=
      zero'.eqTrans (scalar_zero_vec _ _ _).eqSymm
    ipra_rw [put] using [subst_vectorMultiple]
    exact vector_multiple_power _ _ _ _ _ hp room
  · have put : (j ≐ one) :: Γ ⊢[PRAAx] entry A j ≐ scalarVector q D (pw p j) (unit (monicPacket q D R S)) := by
      ipra_rw [last,Common.pw_one] using [subst_scalarVector,subst_entry,pw]
      exact eq.andE₂.andE₂.andE₁
    ipra_rw [put] using [subst_vectorMultiple]
    exact vector_multiple_power _ _ _ _ _ hp room

#print axioms isogeny_at
#print axioms isogeny_normal
#print axioms isogeny_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
