import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialScalar

/-! A sparse product in the lifted monic algebra. The first active
factor initializes the product. Zero exponents leave it unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def selectZero (x a b : PTm n) :=
  eqb x zero*a + monus one (eqb x zero)*b
ipra_subst selectZero

private theorem chooseZero (x a b : PTm n) (h : Γ ⊢[PRAAx] x ≐ zero) :
    Γ ⊢[PRAAx] selectZero x a b ≐ a :=
  (congrAdd ((congrMul (eqb_of_eq h) (.eqRefl _)).eqTrans (one_mul _))
    (mul_eq_zero_of_left (Common.eqb_compl_zero_of_eq h))).eqTrans (add_zero _)

private theorem choosePositive (x a b : PTm n) (h : Γ ⊢[PRAAx] neg (x ≐ zero)) :
    Γ ⊢[PRAAx] selectZero x a b ≐ b :=
  (congrAdd (mul_eq_zero_of_left (eqb_of_ne h))
    ((congrMul (Common.eqb_compl_one_of_ne h) (.eqRefl _)).eqTrans (one_mul _))).eqTrans (zero_add _)

def monomialStep (p D S H X k A i Z : PTm n) :=
  let f := liftPower p D S H (cell X i k) (entry A i)
  selectZero (entry A i) Z (selectZero (totalDegree A i) f (liftMul p D S H Z f))
ipra_subst monomialStep [totalDegree]

private def monoData (p D S H X k A : PTm n) :=
  pairT (pairT (pairT p D) (pairT S H)) (pairT (pairT X k) A)

private def monoBase : PTm 1 :=
  let a := fstT (var 0)
  unit (liftPacket (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)))

private def monoNext : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  monomialStep (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (sndT b) (var 0) (var 1)

def liftMonomial (p D S H X k A N : PTm n) :=
  ap2 (rec2 monoBase monoNext) N (monoData p D S H X k A)
ipra_subst liftMonomial [monoData]

theorem lift_monomial_next (p D S H X k A i : PTm n) :
    Γ ⊢[PRAAx] liftMonomial p D S H X k A (succ i) ≐
      monomialStep p D S H X k A i (liftMonomial p D S H X k A i) := by
  refine (rec2_succ monoBase monoNext i (monoData p D S H X k A)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 monoNext i (liftMonomial p D S H X k A i) (monoData p D S H X k A) ≐ _
  ipra_eval [monoData,monoNext,subst_monomialStep]

theorem lift_monomial_skip (p D S H X k A i : PTm n) (z : Γ ⊢[PRAAx] entry A i ≐ zero) :
    Γ ⊢[PRAAx] liftMonomial p D S H X k A (succ i) ≐ liftMonomial p D S H X k A i :=
  (lift_monomial_next _ _ _ _ _ _ _ _).eqTrans (chooseZero _ _ _ z)

theorem lift_monomial_take (p D S H X k A i : PTm n)
    (nz : Γ ⊢[PRAAx] neg (entry A i ≐ zero)) (z : Γ ⊢[PRAAx] totalDegree A i ≐ zero) :
    Γ ⊢[PRAAx] liftMonomial p D S H X k A (succ i) ≐ liftPower p D S H (cell X i k) (entry A i) :=
  (lift_monomial_next _ _ _ _ _ _ _ _).eqTrans ((choosePositive _ _ _ nz).eqTrans (chooseZero _ _ _ z))

#print axioms lift_monomial_next
#print axioms lift_monomial_skip
#print axioms lift_monomial_take

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
