import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComaximalKernels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse

/-! # Separation for coprime moduli

With a the inverse of p modulo q, write pa = qb + 1. Multiplying
the identity column by pa and −qb separates the two tests for
every choice of integral multipliers. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (inverseResidue inverse_residue_mul)
open RationalBlockTriangular (matAdd matNeg matAdd_comm matAdd_congr_matEq)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_neg)
open RationalMatrixAlgebra (matEq matEq_refl matEq_symm matEq_trans)
open RationalMatrixDistributivity (scaleMat_neg)
open RationalMatrixScaling (scaleMat scaleMat_mul_left)
open RationalMatrixTraceAndProjectors (matSub_eq_of_add)
open RationalMatrixValuation (nat_scale_congr nat_scale_mul)
open RationalNaturalScaling (scale_succ)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D T V p q a b : PTm n}

private theorem scalar_split (e d : PTm n) (eq : Γ ⊢[PRAAx] p*a ≐ succ (q*b)) :
    Γ ⊢[PRAAx] matEq (matAdd (scaleMat (natCode p) (scaleMat (natCode a) e d one) d one)
      (scaleMat (natCode q) (matNeg (scaleMat (natCode b) e d one) d one) d one) d one) e d one := by
  have sum := ipra_chain matEq_trans [nat_scale_mul p a e d one,
    nat_scale_congr e d one eq,matEq_symm (scale_succ (q*b) e d one),
    matAdd_comm (scaleMat (natCode (q*b)) e d one) e d one]
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (scaleMat_neg _ _ _ _))
    (matSub_eq_of_add sum (nat_scale_mul q b e d one))

theorem coprime_separation (ord : Γ ⊢[PRAAx] orderData E e d D)
    (it : Γ ⊢[PRAAx] integerRect T d one) (iv : Γ ⊢[PRAAx] integerRect V d one)
    (hq : Γ ⊢[PRAAx] le two q) (cop : Γ ⊢[PRAAx] gcd p q ≐ one) :
    let A := scaleMat (natCode (inverseResidue p q)) e d one
    let B := matNeg (scaleMat (natCode (quo (p * inverseResidue p q) q)) e d one) d one
    Γ ⊢[PRAAx] separates E e d T p V q (scaleMat (natCode p) A d one)
      (scaleMat (natCode q) B d one) (algMul E d T A) (algMul E d V B) := by
  intro A B
  let a := inverseResidue p q
  let b := quo (p*a) q
  have hit : Γ ⊢[PRAAx] rem (p*a) q ≐ one :=
    (congrAp2 remF (mul_comm p a) (.eqRefl _)).eqTrans
      ((inverse_residue_mul p q (Euler.N_pos hq) cop).eqTrans (Euler.rem_small hq hq))
  have eq : Γ ⊢[PRAAx] p*a ≐ succ (q*b) :=
    (div_mod_eq (p*a) q).eqTrans ((congrAdd (.eqRefl _) hit).eqTrans (succ_eq_add_one _).eqSymm)
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have ia := integer_scale a ie
  have ib := integer_neg (integer_scale b ie)
  unfold separates
  exact ipra_and [integer_scale p ia,integer_scale q ib,integer_product base it ia,
    integer_product base iv ib,scalar_split e d eq,
    scaleMat_mul_left (natCode p) (regRep E d T) A d d one,
    scaleMat_mul_left (natCode q) (regRep E d V) B d d one]

theorem prime_separation (ord : Γ ⊢[PRAAx] orderData E e d D)
    (it : Γ ⊢[PRAAx] integerRect T d one) (iv : Γ ⊢[PRAAx] integerRect V d one)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (ne : Γ ⊢[PRAAx] neg (p ≐ q)) :
    let A := scaleMat (natCode (inverseResidue p q)) e d one
    let B := matNeg (scaleMat (natCode (quo (p * inverseResidue p q) q)) e d one) d one
    Γ ⊢[PRAAx] separates E e d T p V q (scaleMat (natCode p) A d one)
      (scaleMat (natCode q) B d one) (algMul E d T A) (algMul E d V B) :=
  coprime_separation ord it iv hq.andE₁ (Gcd.gcd_distinct_primes hp hq ne)

#print axioms coprime_separation
#print axioms prime_separation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
