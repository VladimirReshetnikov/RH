import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeAction

/-! # The degree weight in the derivative of the clearing argument

Use the truncated subtraction j − 2. The zero and linear rows
will be handled by the order bound on the argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def derivativeWeight : PTm 2 := var 1 * (var 0 * pw (var 1) (monus (var 0) two))

theorem derivative_weight_at (i p : PTm n) :
    Γ ⊢[PRAAx] inst2 derivativeWeight i p ≐ p * (i * pw p (monus i two)) := by
  ipra_eval [derivativeWeight,pw,monus]

theorem cleared_derivative_weights (p k F R S X d L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    let q := pw p k
    let C := monicPower q F R S X (p+one)
    Γ ⊢[PRAAx] clearedDerivative p k F R S X d L A ≐
      degreeWeights derivativeWeight q F d L (jetAct q F R S (wordLength d L) C A) p := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hF] using [subst_clearedDerivative,subst_degreeWeights,subst_jetAct,
    subst_wordLength,subst_monicPower,subst_prime,pw]
  ipra_scope i sh Δ shifting [p,k,F,R,S,X,d,L,A]
  let q := pw p' k'
  let C := monicPower q F' R' S' X' (p'+one)
  have left := cleared_derivative_at p' k' F' R' S' X' d' L' A' i hp hF hi
  have right := degree_weight_at derivativeWeight q F' d' L'
    (jetAct q F' R' S' (wordLength d' L') C A') p' i hi
  have act := jet_act_at q F' R' S' (wordLength d' L') C A' i hi
  refine left.eqTrans (Prf.eqTrans ?_ right.eqSymm)
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ act).eqSymm
  ipra_rw [derivative_weight_at] using [subst_coeffScale]

#print axioms derivative_weight_at
#print axioms cleared_derivative_weights

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
