import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRootWeight

/-! Transfer a projected numerator and its multiplicity at double precision, then drop one common prime power. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)
open GaussianRationalSyntheticBounds (natCode_multiply)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalNormalForm (normalize_well_formed)
open TerminalJetExponential (divisor divisor_positive subst_divisor)
open RationalArithmetic (add_guard)
open RationalAlgebra (multiply_add add_congr multiply_negative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem root_entry (p D d L z c r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hL : Γ ⊢[PRAAx] le (L+L) d)
    (e : Γ ⊢[PRAAx] rem z (pw p (d+d)) ≐ rem (pw p (rootOrder p D d L) * c) (pw p (d+d))) :
    Γ ⊢[PRAAx] rem (expWeight p d L * z * r) (pw p (d+d)) ≐
      rem (pw p d * (naturalWeight p D d L * c * r)) (pw p (d+d)) := by
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (d+d)
  refine (rem_mul_congr pos (rem_mul_congr pos (.eqRefl _) e) (.eqRefl _)).eqTrans ?_
  have h := rem_mul_congr pos (root_weight p D d L hp hD hL) (.eqRefl (rem (c*r) (pw p (d+d))))
  exact (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
    (h.eqTrans (congrAp2 remF (by ipra_ring) (.eqRefl _)))

/-- Passing from precision 2d to d cancels the extra factor used for
the factorial denominator. This also works at degree zero. -/
theorem drop_scale (p d x y z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] agreesAt p (d+d) (multiply (natCode (pw p d)) x) (natCode y))
    (r : Γ ⊢[PRAAx] rem y (pw p (d+d)) ≐ rem (pw p d * z) (pw p (d+d))) :
    Γ ⊢[PRAAx] agreesAt p d x (natCode z) := by
  have comp := agree_chain hp e (agree_congr (.eqRefl _) (natCode_multiply _ _).eqSymm
    (natural_agreement hp r))
  refine cancel_divisible_power p d d _ hp (add_guard _ _) ?_
  exact SpreadCodedPAdicIntegrality.sDivisible_congr _ _
    ((multiply_add _ _ _).eqTrans (add_congr (.eqRefl _) (multiply_negative _ _))).eqSymm comp

#print axioms root_entry
#print axioms drop_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
