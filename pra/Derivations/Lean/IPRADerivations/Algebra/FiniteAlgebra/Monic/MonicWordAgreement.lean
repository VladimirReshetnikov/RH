import IPRADerivations.Algebra.FiniteAlgebra.Monic.DivisionReduction
import IPRADerivations.Algebra.PolynomialWords.ReducedProduct
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Projection of bounded monic products across coefficient moduli

The relation and both arguments agree coefficientwise through the
degree. Padding the arguments by zeros gives agreement through the
working width used by convolution and monic division. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Algebra.PolynomialWords
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open HeckeColengthMonicWordMultiplication (reducedWordProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p N f J H A a B b : PTm n}

/-- Repacking from a smaller base preserves all the original digits. -/
theorem residue_relation_section (f H : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] primeWordAgreement q p f (residueRelation p q f H) H := by
  unfold primeWordAgreement
  ipra_enter [hi] with [hp,h] using [subst_residueRelation]
  ipra_scope i sh Δ shifting [p,q,f,H]
  have hq := le_trans hp h
  have c := coef_lt p' H' i hp
  have e := (residue_relation_at p' q' f' H' i hq hi).eqTrans
    (rem_of_lt (Common.pos_of_one_le hq) (lt_of_lt_of_le c h))
  exact (congrAp2 remF e (.eqRefl _)).eqTrans (rem_of_lt (Common.pos_of_one_le hp) c)

theorem agreement_pad (N : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (hA : Γ ⊢[PRAAx] lt A (pw q f)) (ha : Γ ⊢[PRAAx] lt a (pw p f))
    (e : Γ ⊢[PRAAx] primeWordAgreement q p f A a) :
    Γ ⊢[PRAAx] primeWordAgreement q p N A a := by
  unfold primeWordAgreement
  ipra_enter [_hi] with [hq,hp,hA,ha,e] using [subst_primeWordAgreement]
  ipra_scope i sh Δ shifting [f]
  ipra_cases (lt_or_le i f') as [lo,hi] with [hq,hp,hA,ha,e]
  · exact agreement_at _ _ _ _ _ _ e lo
  · refine (congrAp2 remF (coef_high_zero hq hA hi) (.eqRefl _)).eqTrans ?_
    exact (rem_zero _).eqTrans (coef_high_zero hp ha hi).eqSymm

theorem reduced_product_agreement (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (hd : Γ ⊢[PRAAx] dvd p q) (span : Γ ⊢[PRAAx] le f N)
    (rel : Γ ⊢[PRAAx] primeWordAgreement q p f J H)
    (x : Γ ⊢[PRAAx] primeWordAgreement q p N A a)
    (y : Γ ⊢[PRAAx] primeWordAgreement q p N B b) (i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] rem (coef q (reducedWordProduct q N f J A B) i) p ≐
      coef p (reducedWordProduct p N f H a b) i := by
  have w := width_eq span
  have prod : Γ ⊢[PRAAx] primeWordAgreement q p (f+monus N f) (pmul q N A B) (pmul p N a b) := by
    ipra_rw [w] using [subst_primeWordAgreement,subst_pmul]
    exact convolution_agreement _ _ _ _ _ _ _ hq hp hd x y
  have fit : Γ ⊢[PRAAx] lt (pmul p N a b) (pw p (f+monus N f)) := by
    ipra_rw [w] using [subst_pmul]
    exact pmul_lt _ _ _ _ hp
  have div := monic_prime_division_agreement q p _ f (monus N f) J H _ _ hq hp
    (eq_of_dvd' (Common.pos_of_one_le hp) hd) rel prod fit
  exact agreement_at _ _ _ _ _ _ div (lt_of_lt_of_le hi (le_add_right _ _))

#print axioms residue_relation_section
#print axioms agreement_pad
#print axioms reduced_product_agreement

end LeanProofs.IPRA.Algebra.FiniteAlgebra
