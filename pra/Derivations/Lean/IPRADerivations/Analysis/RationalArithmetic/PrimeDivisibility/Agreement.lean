import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Scalar
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.RationalAlgebra
import IPRADerivations.DiophantineNumberTheory.MinkowskiCenters
import IPRADerivations.Core.LinearCombination
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Agreement of rational numbers modulo a prime power

Impose integrality and the divisibility bound on the difference.
Neither of the two original denominators needs to be a unit.
Addition and multiplication by an integral factor preserve agreement. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open RationalSupMetric (denominatorOf numeratorOf)
open RationalArithmetic (add negative multiply represents subst_add subst_negative)
open RationalRepresentations (represents_self represents_add)
open RationalAlgebra (add_congr negative_congr add_shuffle negative_add multiply_add multiply_negative)
open RationalNormalForm (denominator_positive absolute_scale_right)
open RationalDeterminantPrimeIntegral (integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def agreesAt (p k x y : PTm n) := sDivisible p k (add x (negative y))
ipra_subst agreesAt

theorem absolute_multiple (p k z D : PTm n) (u : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] sDivisible p k z) (rep : Γ ⊢[PRAAx] represents z u D) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs u) := by
  have eq := ((absolute_scale_right u (denominatorOf z) (Γ := Γ)).eqSymm.eqTrans
    (zabs_congr (ZT.toZ_eq rep))).eqTrans (absolute_scale_right (numeratorOf z) D)
  apply dvd_pw_cancel_of_not_dvd hp (Common.pos_of_one_le (denominator_positive z)) h.andE₁
  exact dvd_congr (eq.eqSymm.eqTrans (mul_comm _ _))
    (dvd_mul' (pw_pos' (Common.pos_of_two_le hp.andE₁) _) D h.andE₂)

theorem agree_self (p k t : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] agreesAt p k t t := by
  refine sDivisible_of_represents (a := ZT.ofNat zero) hp (RationalArithmetic.add_guard _ _)
    (le_refl one) (not_dvd_one hp.andE₁)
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

theorem agree_sum (A B : PTm 2) (p k N x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      agreesAt (Syn.shift p) (Syn.shift k) (inst2 A (var 0) (Syn.shift x))
        (inst2 B (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] agreesAt p k (RationalFiniteSum.sum A N x) (RationalFiniteSum.sum B N y) := by
  ipra_induct_upto N using [subst_agreesAt,RationalFiniteSum.subst_sum]
  · exact agree_congr (RationalFiniteSum.sum_zero _ _).eqSymm
      (RationalFiniteSum.sum_zero _ _).eqSymm (agree_self _ _ _ hp)
  · ipra_step [ih,hi] with [hp] using [subst_agreesAt,RationalFiniteSum.subst_sum,subst_prime]
    exact agree_congr (RationalFiniteSum.sum_succ _ _ _).eqSymm
      (RationalFiniteSum.sum_succ _ _ _).eqSymm (agree_add hp ih (h.allOpen.wk.wk.impE hi))

theorem agree_integral_factor {p k a b c : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] integral p c) (h : Γ ⊢[PRAAx] agreesAt p k a b) :
    Γ ⊢[PRAAx] agreesAt p k (multiply c a) (multiply c b) :=
  sDivisible_congr _ _ ((multiply_add _ _ _).eqTrans
    (RationalAlgebra.add_congr (.eqRefl _) (multiply_negative _ _)))
    (sDivisible_congr_exp _ _ (zero_add k)
      (sDivisible_multiply hp (sDivisible_zero_exp hc) h))

#print axioms absolute_multiple
#print axioms agree_self
#print axioms agree_congr
#print axioms agree_add
#print axioms agree_sum
#print axioms agree_integral_factor

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
