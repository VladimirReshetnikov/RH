import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations
import IPRADerivations.Foundations.SequenceBounds

/-! # Signed denominator exponents with bounded support

Read the valuation of the denominator minus that of the absolute
numerator, omitting the numerator when it is zero. In particular
a normalized zero contributes no prime factors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.SequenceBounds (first_projection_le second_projection_le)
open FactorVector (subst_val)
open Primes (prime)
open RationalSupMetric (numeratorOf denominatorOf subst_denominatorOf subst_numeratorOf)
open LeanProofs.IPRA.Signum (sg sg_zero)
open Valuation (val)
open ValuationMul (val_zero_of_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x M : PTm n}

def denominatorExponent (p x : PTm n) : ZT n :=
  let a := zabs (numeratorOf x)
  ⟨val p (denominatorOf x), sg a * val p a⟩

def supportBound (M : PTm n) := succ (succ (M+M))

@[simp] theorem subst_denominatorExponent {k : ℕ} (σ : Fin n → PTm k) (p x : PTm n) :
    ZT.subst σ (denominatorExponent p x) =
      denominatorExponent (Syn.subst σ p) (Syn.subst σ x) := by
  simp only [denominatorExponent,ZT.subst,subst_val,subst_zabs,numeratorOf,subst_fstT,subst_sndT,subst_denominatorOf,
    sg,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,PTm.subst_monus]

ipra_subst supportBound

theorem denominator_le (p x : PTm n) :
    Γ ⊢[PRAAx] zle (-(value p x)) (denominatorExponent p x) := by
  let a := zabs (numeratorOf x)
  exact add_le_add_left _ (le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right
    (val p a) (Common.sg_le_one a)))

theorem denominator_exact (p : PTm n) (h : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] ZT.eq (-(value p x)) (denominatorExponent p x) :=
  congrAdd (.eqRefl _) ((congrMul (Common.sg_of_one_le h) (.eqRefl _)).eqTrans (one_mul _))

private theorem outside (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] le one x)
    (small : Γ ⊢[PRAAx] lt x p) : Γ ⊢[PRAAx] val p x ≐ zero := by
  have pos := Common.pos_of_one_le hx
  exact val_zero_of_not_dvd hp.andE₁ pos
    (.impI (lt_irrefl _ _ (le_trans small.wk (dvd_le' (Common.pos_of_two_le hp.wk.andE₁)
      Prf.hyp0 pos.wk))))

theorem value_nonnegative_of_lt (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt (denominatorOf x) p) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p x) := by
  have z := outside hp (Common.one_le_succ (sndT x)) h
  exact le_congr ((zero_add _).eqTrans z).eqSymm (add_zero _).eqSymm (zero_le _)

theorem denominator_outside (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] le x M)
    (big : Γ ⊢[PRAAx] le (supportBound M) p) :
    Γ ⊢[PRAAx] ZT.eq (denominatorExponent p x) (ZT.ofNat zero) := by
  let a := zabs (numeratorOf x)
  have small : Γ ⊢[PRAAx] lt a p := by
    have h := le_trans (first_projection_le x) hx
    have e : Γ ⊢[PRAAx] le a (M+M) := Common.add_le_add
      (le_trans (Common.monus_le_self _ _) (le_trans (first_projection_le _) h))
      (le_trans (Common.monus_le_self _ _) (le_trans (second_projection_le _) h))
    exact le_trans (Order.succ_le_succ (le_trans e (le_succ_self _))) big
  have den := outside hp (Common.one_le_succ (sndT x))
    (le_trans (Order.succ_le_succ (Order.succ_le_succ (le_trans (second_projection_le x)
      (le_trans hx (le_add_right _ _))))) big)
  have num : Γ ⊢[PRAAx] sg a * val p a ≐ zero := by
    ipra_cases zero_or_succ a as [z,pos] with [hp,small]
    · exact mul_eq_zero_of_left ((congrMonus (.eqRefl one)
        (congrMonus (.eqRefl one) z)).eqTrans sg_zero)
    · exact mul_eq_zero_of_right (outside hp (Order.zero_lt_of_eq_succ pos) small)
  exact congrAdd den num.eqSymm

#print axioms denominator_le
#print axioms denominator_exact
#print axioms value_nonnegative_of_lt
#print axioms denominator_outside

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
