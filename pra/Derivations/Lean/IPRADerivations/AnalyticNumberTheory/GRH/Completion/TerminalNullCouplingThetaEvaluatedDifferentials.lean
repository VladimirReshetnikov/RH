import IPRADerivations.Algebra.FiniteSeries.EvaluationIdentities
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedDifferentials

/-! # Evaluate the two projected differentials

After substitution of Y, the velocity still cancels the invariant
differential. Its product with the signed differential recovers
the negative of the selected component of the X coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem evaluated_omega_mul (q D I R S d a E Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two)
    (low : Γ ⊢[PRAAx] jetVanish q D (succ d) Y one) :
    let e := evalJet q D R S d (succ d) Y
    Γ ⊢[PRAAx] jetMul q D R S (succ d) (e (projectedOmega q D I R S d a E))
      (e (projectedVelocity q D I R S d a E)) ≐ jetUnit q D R S (succ d) :=
  eval_jet_mul_eq_unit _ _ _ _ _ _ _ _ hq hD hR low
    (projected_omega_mul _ _ _ _ _ _ _ _ hq hD hR hd he)

theorem evaluated_chi_mul (q p D I R S d a E Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two)
    (low : Γ ⊢[PRAAx] jetVanish q D (succ d) Y one) :
    let e := evalJet q D R S d (succ d) Y
    Γ ⊢[PRAAx] jetMul q D R S (succ d) (e (projectedChi q p D I R S d a E))
      (e (projectedVelocity q D I R S d a E)) ≐ jetScale q D (succ d) (pred q)
        (e (congruencePart q D (succ d) I (pred p) (projectedX q D R S d a E))) :=
  eval_jet_mul_eq_scale _ _ _ _ _ _ _ _ _ _ hq hD hR low
    (projected_chi_mul _ _ _ _ _ _ _ _ _ hq hD hR hd he)

#print axioms evaluated_omega_mul
#print axioms evaluated_chi_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
