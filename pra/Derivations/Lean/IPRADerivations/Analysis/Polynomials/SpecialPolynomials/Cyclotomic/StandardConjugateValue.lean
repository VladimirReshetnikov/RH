import IPRADerivations.Algebra.FiniteSeries.ConjugateRoots
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.StandardOppositeValue

/-! # Evaluation at the conjugate pair of generators

Invert the labelled cyclotomic root and negate the quadratic generator
at the same precision. Both operations take place in the coefficient
algebra of the original point. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Coefficients (coeffMul coeffPower coeffUnit subst_coeffPower)
open CyclotomicRowsIntegerCompanion (integerRows)
open OppositeOrder (order subst_order)
open TerminalVacuumQuadraticProductRows (constantRows basisRows)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D δ j k i G H K L : PTm n}

def conjugatePoint (p D k i : PTm n) :=
  coeffPower (pw p k) (order p D) (oppositeRelation p D k) zero (oppositePoint p D k i) (pred D)

ipra_subst conjugatePoint [subst_coeffPower,subst_oppositePoint,subst_order,subst_oppositeRelation,
  pw,PTm.subst_pred]

def conjugateValue (p D δ k i G H : PTm n) :=
  quadraticValue (pw p k) (order p D) (oppositeRelation p D k) zero
    (conjugatePoint p D k i) (coeffNeg (pw p k) (order p D) (oppositeSquare p D δ k)) (phi D) G H

ipra_subst conjugateValue [subst_quadraticValue,subst_conjugatePoint,subst_coeffNeg,
  subst_oppositeSquare,subst_order,subst_oppositeRelation,pw,phi]

theorem conjugate_point_spec (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (hi : Γ ⊢[PRAAx] lt i (phi D)) :
    let q := pw p k
    let c := order p D
    let R := oppositeRelation p D k
    Γ ⊢[PRAAx] coeffMul q c R zero (conjugatePoint p D k i) (oppositePoint p D k i) ≐
      coeffUnit q c R zero ⋏ separatedPowers q c R zero (conjugatePoint p D k i) D := by
  have sep := opposite_point_separated hp hk hD nd small large hi
  exact .andI (coeff_inverse_of_period hD sep.andE₁)
    (separated_inverse_powers (le_trans hp.andE₁ (le_base_pw hk)) (Common.one_le_succ _)
      (opposite_relation_lt D k hp.andE₁) hD sep)

theorem conjugate_value_mul_of_powers (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (powers : Γ ⊢[PRAAx] readsPowers (pw p k) (order p D) (oppositeRelation p D k) zero
      (conjugatePoint p D k i) D)
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero)
    (a : Γ ⊢[PRAAx] integerRows K (phi D) zero) (b : Γ ⊢[PRAAx] integerRows L (phi D) zero) :
    let E := conjugateValue p D δ k i
    Γ ⊢[PRAAx] E (constantRows D δ G H K L) (basisRows D G H K L) ≐
      coeffMul (pw p k) (order p D) (oppositeRelation p D k) zero (E G H) (E K L) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hc : Γ ⊢[PRAAx] le one (order p D) := Common.one_le_succ _
  have pair := opposite_pair hp hk hD nd small large miss
  have fit := DyadicConductor.phi_range hD (gcd_prime hp nd) small large
  exact quadratic_value_mul hq hc (opposite_relation_lt D k hp.andE₁) hD fit.andE₂ powers
    ((coeff_mul_neg_neg _ _ _ _ (le_trans Common.one_le_two hq) hc).eqTrans
      pair.andE₂.andE₂.andE₂.andE₁) g h a b

#print axioms conjugate_point_spec
#print axioms conjugate_value_mul_of_powers

end LeanProofs.IPRA.Analysis.RationalMonicAction
