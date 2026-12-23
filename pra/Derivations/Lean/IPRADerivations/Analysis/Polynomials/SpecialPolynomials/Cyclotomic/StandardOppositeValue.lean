import IPRADerivations.Algebra.FiniteSeries.StandardOppositePoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.QuadraticEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicConductor

/-! # Evaluating an integral pair at a prescribed pair of roots

Use the computed point of order D and the simultaneous lift of the
quadratic generator. A power of two dividing D but missing p+1 ensures
both the extension degree condition and the required totient bound. -/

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
open Coefficients (coeffMul)
open CyclotomicRowsIntegerCompanion (integerRows)
open OppositeOrder (order subst_order)
open TerminalVacuumQuadraticProductRows (constantRows basisRows)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D δ j k i G H K L : PTm n}

def oppositeValue (p D δ k i G H : PTm n) :=
  quadraticValue (pw p k) (order p D) (oppositeRelation p D k) zero
    (oppositePoint p D k i) (oppositeSquare p D δ k) (phi D) G H

ipra_subst oppositeValue [subst_quadraticValue,subst_oppositePoint,subst_oppositeSquare,
  subst_order,subst_oppositeRelation,pw,phi]

theorem opposite_value_mul_of_powers (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (powers : Γ ⊢[PRAAx] readsPowers (pw p k) (order p D) (oppositeRelation p D k) zero
      (oppositePoint p D k i) D)
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero)
    (a : Γ ⊢[PRAAx] integerRows K (phi D) zero) (b : Γ ⊢[PRAAx] integerRows L (phi D) zero) :
    let E := oppositeValue p D δ k i
    Γ ⊢[PRAAx] E (constantRows D δ G H K L) (basisRows D G H K L) ≐
      coeffMul (pw p k) (order p D) (oppositeRelation p D k) zero (E G H) (E K L) := by
  have pair := opposite_pair hp hk hD nd small large miss
  have fit := DyadicConductor.phi_range hD (gcd_prime hp nd) small large
  exact quadratic_value_mul (le_trans hp.andE₁ (le_base_pw hk)) (Common.one_le_succ _)
    (opposite_relation_lt D k hp.andE₁) hD fit.andE₂ powers
    pair.andE₂.andE₂.andE₂.andE₁ g h a b

#print axioms opposite_value_mul_of_powers

end LeanProofs.IPRA.Analysis.RationalMonicAction
