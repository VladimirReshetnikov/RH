import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftPairing

/-! Raise a scaled vector to a lifted power. The induction uses an equality of packed vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open ReplaySource (scale_mul scale_entry scale_unit from_scalar to_scalar lifted_to_scalar)
open HeckeColengthResidueAlgebra (product_fold_zero product_fold_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem power_start (p F S H X : PTm n) :
    Γ ⊢[PRAAx] liftPower p F S H X zero ≐ unit (liftPacket p F S H) :=
  product_fold_zero (var 1) _ _ _ _ X

private theorem power_step (p F S H X k : PTm n) :
    Γ ⊢[PRAAx] liftPower p F S H X (succ k) ≐ liftMul p F S H (liftPower p F S H X k) X :=
  product_fold_succ (var 1) _ _ _ _ k X

theorem scale_power (p F S H c X U k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hx : Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F c X U) :
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F (pw c k)
      (liftPower p F S H X k) (liftPower p F S H U k) := by
  refine from_scalar _ _ _ _ _ ?_
  ipra_induct k using [subst_scalarVector,subst_liftPower]
  · ipra_rw [pw_zero,power_start,power_start] using [subst_scalarVector]
    exact lifted_to_scalar _ _ _ _ _ _ _ ⟨_,_,rfl⟩ (scale_unit _ _ _ _ hp)
  · ipra_step [ih] with [hp,hF,hx] using [subst_prime,subst_scalarVector,subst_liftPower,
      subst_scaledCoordinates]
    ipra_scope i sh Δ shifting [c]
    ipra_rw [pw_succ c' i,power_step,power_step] using [subst_scalarVector]
    exact lifted_to_scalar _ _ _ _ _ _ _ ⟨_,_,rfl⟩ (scale_mul _ _ _ _ _ _ _ _ _ _ hp hF
      (from_scalar _ _ _ _ _ ih) hx)

#print axioms scale_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
