import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeRows

/-! # Ordinary products of the cleared derivative sequences

The table of cleared rows supplies both inputs to each Cauchy product.
Use its defining equation only up to the order under consideration. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem derivative_X_through (p k F N H m : PTm n) (hm : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F)
        (weight (Syn.shift p) (Syn.shift k) (var 0 + var 0) (var 0))
        (inst2 readX (var 0) (Syn.shift H)) ≐
          inst2 readX (var 0) (Syn.shift (derivativeRows p k F N H))) := by
  ipra_enter [hi] with [hm] using [subst_derivativeRows]
  exact (readX_row (derivative_row_at _ _ _ _ _ _ (le_trans hi hm))).eqSymm

theorem derivative_T_through (p k F N H m : PTm n) (hm : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F)
        (weight (Syn.shift p) (Syn.shift k) (var 0 + var 0) (var 0))
        (inst2 readT (var 0) (Syn.shift H)) ≐
          inst2 readT (var 0) (Syn.shift (derivativeRows p k F N H))) := by
  ipra_enter [hi] with [hm] using [subst_derivativeRows]
  exact (readT_row (derivative_row_at _ _ _ _ _ _ (le_trans hi hm))).eqSymm

theorem derivative_V_through (p k F N H m : PTm n) (hm : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      coeffScale (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F)
        (weight (Syn.shift p) (Syn.shift k) (var 0 + var 0) (var 0))
        (inst2 readV (var 0) (Syn.shift H)) ≐
          inst2 readV (var 0) (Syn.shift (derivativeRows p k F N H))) := by
  ipra_enter [hi] with [hm] using [subst_derivativeRows]
  exact (readV_row (derivative_row_at _ _ _ _ _ _ (le_trans hi hm))).eqSymm

theorem derivative_XX (p k F R S N H i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] le i N) :
    let q := pw p k
    let C := derivativeRows p k F N H
    Γ ⊢[PRAAx] coeffScale q F (weight p k (i+i) i) (binomialConvolution readX readX q F R S H H i) ≐
      cauchy readX readX q F R S C C i :=
  derivative_convolution _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF
    (derivative_X_through _ _ _ _ _ _ hi) (derivative_X_through _ _ _ _ _ _ hi)

theorem derivative_TV (p k F R S N H i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hi : Γ ⊢[PRAAx] le i N) :
    let q := pw p k
    let C := derivativeRows p k F N H
    Γ ⊢[PRAAx] coeffScale q F (weight p k (i+i) i) (binomialConvolution readT readV q F R S H H i) ≐
      cauchy readT readV q F R S C C i :=
  derivative_convolution _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF
    (derivative_T_through _ _ _ _ _ _ hi) (derivative_V_through _ _ _ _ _ _ hi)

#print axioms derivative_X_through
#print axioms derivative_T_through
#print axioms derivative_V_through
#print axioms derivative_XX
#print axioms derivative_TV

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
