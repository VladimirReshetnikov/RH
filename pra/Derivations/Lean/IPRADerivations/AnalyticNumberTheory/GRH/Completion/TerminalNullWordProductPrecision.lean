import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualIntegralSum

/-! Lower the precision required before the allowance is applied. The two scalars may be applied in either order. -/

set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply multiply_guard)
open RationalAlgebra (multiply_associative multiply_congr multiply_commutative multiply_add multiply_negative add_congr)
open RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_normalize sDivisible_mono sDivisible_congr
  sDivisible_multiply sDivisible_congr_exp)
open LiftDual (integral_of_cleared_agreement pairing pairing_agrees columnAt clearing scaleAt)
open ReplayLinear (commonOrder common_scale_order)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem allowance_precision (p K h x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] agreesAt p (monus K h) x y) :
    Γ ⊢[PRAAx] agreesAt p K (multiply (natCode (pw p h)) x) (multiply (natCode (pw p h)) y) := by
  have fac : Γ ⊢[PRAAx] sDivisible p h (natCode (pw p h)) :=
    sDivisible_normalize hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
      (dvd_congr (zabs_ofNat _).eqSymm (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_of_eq'
        (Common.pos_pw (Common.pos_of_two_le hp.andE₁) h) (w := one) (by ipra_ring)))
  refine sDivisible_congr _ _ ((multiply_add _ _ _).eqTrans
    (add_congr (.eqRefl _) (multiply_negative _ _))) ?_
  exact sDivisible_mono hp (Common.le_add_monus K h) (sDivisible_multiply hp fac eq)

theorem scale_swap (a b x : PTm n) :
    Γ ⊢[PRAAx] multiply a (multiply b x) ≐ multiply b (multiply a x) :=
  (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))

theorem paid_agreement (p K h c x z y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (read : Γ ⊢[PRAAx] agreesAt p K (multiply (natCode c) x) z)
    (eq : Γ ⊢[PRAAx] agreesAt p (monus K h) z (multiply (natCode c) y)) :
    Γ ⊢[PRAAx] agreesAt p K (multiply (natCode c) (multiply (natCode (pw p h)) x))
      (multiply (natCode c) (multiply (natCode (pw p h)) y)) :=
  agree_congr (scale_swap _ _ _) (scale_swap _ _ _) (allowance_precision _ _ _ _ _ hp
    (agree_chain hp (sDivisible_mono hp (Common.monus_le_self K h) read) eq))

#print axioms allowance_precision
#print axioms scale_swap
#print axioms paid_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
