import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyCross

/-! Rational agreement modulo a prime power is reflexive and additive. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open Valuation (pw_pos')
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open RationalSupMetric (denominatorOf numeratorOf)
open RationalArithmetic (add negative multiply represents subst_add subst_negative subst_multiply)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalAlgebra (add_congr negative_congr multiply_congr add_shuffle negative_add multiply_add
  multiply_negative multiply_associative multiply_commutative)
open RationalNormalForm (denominator_positive absolute_scale_right)
open SpreadCodedPAdicIntegrality (sDivisible subst_sDivisible sDivisible_add sDivisible_congr
  sDivisible_of_represents sDivisible_normalize sDivisible_multiply sDivisible_zero_exp
  sDivisible_congr_exp)
open private dvd_pw_cancel_of_not_dvd from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem agree_self (p k t : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] agreesAt p k t t := by
  refine sDivisible_of_represents (a := ZT.ofNat zero) hp (RationalArithmetic.add_guard _ _)
    (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
    (dvd_congr (zabs_ofNat _).eqSymm (rem_zero _)) ?_
  have r := represents_add _ _ _ _ _ _ (represents_self (Γ := Γ) t) (RationalArithmetic.negative_value t)
  apply LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters.integer_cancel
    (denominatorOf t * denominatorOf t) _ _
    (Common.one_le_mul _ _ (denominator_positive t) (denominator_positive t))
  ipra_lc [represents] ZT.toZ_eq r

theorem agree_congr {p k x y x' y' : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y')
    (h : Γ ⊢[PRAAx] agreesAt p k x y) : Γ ⊢[PRAAx] agreesAt p k x' y' :=
  sDivisible_congr _ _ (add_congr hx (negative_congr hy)) h

theorem agree_add {p k a b c d : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k a b) (g : Γ ⊢[PRAAx] agreesAt p k c d) :
    Γ ⊢[PRAAx] agreesAt p k (add a c) (add b d) :=
  sDivisible_congr _ _ ((add_shuffle _ _ _ _).eqTrans
    (add_congr (.eqRefl _) (negative_add _ _).eqSymm)) (sDivisible_add hp h g)

#print axioms agree_self
#print axioms agree_congr
#print axioms agree_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
