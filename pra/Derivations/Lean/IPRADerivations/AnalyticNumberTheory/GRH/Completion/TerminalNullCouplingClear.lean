import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductPrecision

/-! The difference of two rational coefficients is integral at p exactly when
multiplying both by p^d gives agreement at precision d. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply add_guard)
open RationalAlgebra (multiply_add multiply_negative add_congr)
open SpreadCodedPAdicIntegrality (sDivisible_congr_all sDivisible_congr_exp)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem clear_agreement (p d x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] agreesAt p d (multiply (natCode (pw p d)) x) (multiply (natCode (pw p d)) y)) :
    Γ ⊢[PRAAx] agreesAt p zero x y := by
  refine cancel_divisible_power p zero d _ hp (add_guard _ _) ?_
  exact sDivisible_congr_all (.eqRefl p) (zero_add d).eqSymm
    ((multiply_add _ _ _).eqTrans (add_congr (.eqRefl _) (multiply_negative _ _))).eqSymm e

theorem cleared_of_agreement (p d x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] agreesAt p zero x y) :
    Γ ⊢[PRAAx] agreesAt p d (multiply (natCode (pw p d)) x) (multiply (natCode (pw p d)) y) :=
  allowance_precision p d d x y hp (sDivisible_congr_exp p _ (monus_self d).eqSymm e)

#print axioms clear_agreement
#print axioms cleared_of_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
