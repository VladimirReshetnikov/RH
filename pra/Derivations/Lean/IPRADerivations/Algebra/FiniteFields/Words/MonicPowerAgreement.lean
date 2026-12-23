import IPRADerivations.Algebra.FiniteFields.Words.MonicMatrixLift
import IPRADerivations.Algebra.FiniteFields.Words.Power

/-! # Projecting powers in a monic quotient

The reduced product and its power recursion work over composite
moduli as well. Use equality of packed words as the induction
formula, recovering digit agreement for the multiplication step. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicWordMultiplication (reduced_word_product_lt)
open WordField (mul subst_mul power subst_power initial advance fits)
open LeanProofs.IPRA.Algebra.PolynomialWords (primeWordAgreement subst_primeWordAgreement)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
  (residueRelation subst_residueRelation agreement_pad reduced_product_agreement)
open private equality_from_agreement agreement_from_equality from
  IPRADerivations.Algebra.FiniteAlgebra.Monic.DivisionReduction

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d J H A a B b Z z : PTm n}

theorem monic_mul_lt (A B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hJ : Γ ⊢[PRAAx] lt J (pw q d)) :
    Γ ⊢[PRAAx] lt (mul q d J A B) (pw q d) :=
  reduced_word_product_lt _ _ _ _ _ _ hq hJ (fits d)

theorem monic_power_lt (Z u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] lt J (pw q d)) :
    Γ ⊢[PRAAx] lt (power q d J Z u) (pw q d) := by
  ipra_cases (zero_or_succ u) as [zeroExp,nextExp] with [hq,hd,hJ]
  · ipra_rw [zeroExp,initial] using [subst_power]
    exact lt_of_lt_of_le hq (le_base_pw hd)
  · ipra_rw [nextExp,advance] using [subst_power]
    exact monic_mul_lt _ _ hq hJ

theorem monic_one_agreement (d : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) : Γ ⊢[PRAAx] primeWordAgreement q p d one one := by
  have e := monomial_agreement d zero hq hp
  ipra_rw [xw_zero_eq,xw_zero_eq] at e using [subst_primeWordAgreement]
  exact e

theorem monic_mul_agreement (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (hv : Γ ⊢[PRAAx] dvd p q) (hA : Γ ⊢[PRAAx] lt A (pw q d)) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hB : Γ ⊢[PRAAx] lt B (pw q d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (rel : Γ ⊢[PRAAx] primeWordAgreement q p d J H)
    (ea : Γ ⊢[PRAAx] primeWordAgreement q p d A a)
    (eb : Γ ⊢[PRAAx] primeWordAgreement q p d B b) :
    Γ ⊢[PRAAx] primeWordAgreement q p d (mul q d J A B) (mul p d H a b) := by
  unfold primeWordAgreement
  ipra_enter [hi] with [hq,hp,hv,hA,ha,hB,hb,rel,ea,eb] using
    [subst_mul,subst_primeWordAgreement,dvd]
  exact reduced_product_agreement hq hp hv (fits _) rel
    (agreement_pad _ hq hp hA ha ea) (agreement_pad _ hq hp hB hb eb) _ hi

theorem monic_power_project (u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] dvd p q)
    (hJ : Γ ⊢[PRAAx] lt J (pw q d)) (hH : Γ ⊢[PRAAx] lt H (pw p d))
    (hZ : Γ ⊢[PRAAx] lt Z (pw q d)) (hz : Γ ⊢[PRAAx] lt z (pw p d))
    (rel : Γ ⊢[PRAAx] primeWordAgreement q p d J H)
    (ez : Γ ⊢[PRAAx] primeWordAgreement q p d Z z) :
    Γ ⊢[PRAAx] residueRelation q p d (power q d J Z u) ≐ power p d H z u := by
  have l := le_trans Common.one_le_two hp
  ipra_induct u using [subst_power,subst_residueRelation]
  · ipra_rw [initial,initial] using [subst_residueRelation]
    exact equality_from_agreement _ _ _ _ _ l (lt_of_lt_of_le hp (le_base_pw hd))
      (monic_one_agreement d hq hp)
  · ipra_step [ih] with [hq,hp,hd,hv,hJ,hH,hZ,hz,rel,ez,l] using
      [subst_power,subst_residueRelation,subst_primeWordAgreement,dvd]
    ipra_rw [advance,advance] using [subst_residueRelation]
    have old := agreement_from_equality _ _ _ _ _ l ih
    exact equality_from_agreement _ _ _ _ _ l (monic_mul_lt _ _ hp hH)
      (monic_mul_agreement (le_trans Common.one_le_two hq) l hv
        (monic_power_lt _ _ hq hd hJ) (monic_power_lt _ _ hp hd hH) hZ hz rel old ez)

theorem monic_power_agreement (u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] dvd p q)
    (hJ : Γ ⊢[PRAAx] lt J (pw q d)) (hH : Γ ⊢[PRAAx] lt H (pw p d))
    (hZ : Γ ⊢[PRAAx] lt Z (pw q d)) (hz : Γ ⊢[PRAAx] lt z (pw p d))
    (rel : Γ ⊢[PRAAx] primeWordAgreement q p d J H)
    (ez : Γ ⊢[PRAAx] primeWordAgreement q p d Z z) :
    Γ ⊢[PRAAx] primeWordAgreement q p d (power q d J Z u) (power p d H z u) :=
  agreement_from_equality _ _ _ _ _ (le_trans Common.one_le_two hp)
    (monic_power_project u hq hp hd hv hJ hH hZ hz rel ez)

#print axioms monic_mul_lt
#print axioms monic_power_lt
#print axioms monic_one_agreement
#print axioms monic_mul_agreement
#print axioms monic_power_project
#print axioms monic_power_agreement

end LeanProofs.IPRA.Algebra.FiniteFields
