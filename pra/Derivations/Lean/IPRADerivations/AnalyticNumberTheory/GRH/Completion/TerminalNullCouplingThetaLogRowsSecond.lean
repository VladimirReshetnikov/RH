import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLogRemainders
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeTargetHigh
import IPRADerivations.Algebra.FiniteSeries.JetEulerDilation
import IPRADerivations.Algebra.FiniteSeries.LogSecondTarget

/-! # The inert logarithmic rows from one second derivative identity

Read the two sides after applying E(E−1) at a degree above p.
The coefficient comparison keeps the common multiplier p(j−1)
and hence does not divide by a possibly noninvertible degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logSecondEquation (p k D R S d a H : PTm n) :=
  let q := pw p k
  let N := succ d
  let X := MonicBasis.basis q D one
  let A := congruencePart q D N (CurveBranch.inert.period p) (pred p) (translatedX p k D R S d a)
  let L := jetAct q D R S N (generatorPower q D R S (p+one)) (jetDilation q D N p H)
  let E := jetEuler q D N
  E (jetAdd q D N (E L) (jetScale q D N (pred q) L)) ≐
    logSecondTarget q D R S N p X (jetRescale q D R S N X A)
ipra_subst logSecondEquation [pw,MonicBasis.subst_basis,subst_congruencePart,CurveBranch.subst_period,
  subst_translatedX,subst_jetAct,subst_generatorPower,subst_jetDilation,subst_jetEuler,subst_jetAdd,
  subst_jetScale,subst_logSecondTarget,subst_jetRescale]

theorem log_row_second (p k D R S d a h H j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (high : Γ ⊢[PRAAx] lt p j)
    (eq : Γ ⊢[PRAAx] logSecondEquation p k D R S d a H) :
    Γ ⊢[PRAAx] logRow (pw p k) p D R S (slopeData p k D R S d a h) j (entry H j) := by
  let q := pw p k
  let X := MonicBasis.basis q D one
  let I := CurveBranch.inert.period p
  let A := congruencePart q D (succ d) I (pred p) (translatedX p k D R S d a)
  have square := le_trans hp.andE₁ (le_base_pw Common.one_le_two)
  have hI : Γ ⊢[PRAAx] le one I :=
    Common.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_two_le square) square)
  have hj₂ := le_trans hp.andE₁ (le_of_lt high)
  have left := jet_euler_second_factored q D R S (succ d) p (generatorPower q D R S (p+one))
    H j _ (le_trans Common.one_le_two hq) hD hj (derivative_weight_mul p j hj₂)
  have right := log_second_target_at q D R S (succ d) p X A j hq hD hR hj₂ hj
  have target := slope_target_high p k D I R S d a h j hp hq hD hR hI high (Common.le_of_lt_succ hj)
  exact left.eqSymm.eqTrans ((entry_congr eq (.eqRefl j)).eqTrans (right.eqTrans target.eqSymm))

theorem log_rows_second (p k D R S d a h H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (eq : Γ ⊢[PRAAx] logSecondEquation p k D R S d a H) :
    Γ ⊢[PRAAx] logRows (pw p k) p D R S (slopeData p k D R S d a h) d H := by
  unfold logRows
  ipra_enter [hj,high] with [hp,hq,hD,hR,eq] using [subst_prime,pw,subst_slopeData,subst_logSecondEquation]
  exact log_row_second _ _ _ _ _ _ _ _ _ _ hp hq hD hR hj high eq

#print axioms subst_logSecondEquation
#print axioms log_row_second
#print axioms log_rows_second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
