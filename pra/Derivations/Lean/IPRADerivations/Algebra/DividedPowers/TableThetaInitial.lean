import IPRADerivations.Algebra.DividedPowers.TablePrimeSpeed
import IPRADerivations.Algebra.DividedPowers.CurveThetaQuotient

/-! # The initial coefficient of a theta polynomial certificate

Evaluation at the initial point sends the cubic H to zero and its
half derivative K to two. Thus the constant correction fixes twice
the first derivative of the denominator at the initial point. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def initialHom (hn : Γ ⊢[PRAAx] le one c.N) : Carrier c →+* Carrier c where
  toFun := row c zero hn
  map_zero' := row_zero c _ _
  map_one' := row_one c _
  map_add' := row_add c _ _
  map_mul' := row_zero_mul c _

theorem theta_polynomial_initial (a x X r k b m P e : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (hX : row c zero hn (ofTable c X) = 0) (hb : row c zero hn (ofTable c b) = 0)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (test : thetaPolynomialTest c a x X r k b m P (constantTable c e)) :
    let dP := polyDerivative c.q c.F (succ (succ m)) P
    let B := evalTable c.q c.F c.R c.S (succ m) (succ c.N) x dP
    2 * row c zero hn (ofTable c B) = constantTable c e := by
  let D := evalTable c.q c.F c.R c.S (succ (succ m)) (succ c.N) x P
  let f := initialHom c hn
  have hd : f (ofTable c D) = 1 := row_initial_unit c hn
    (eval_table_unit_at_zero _ _ _ _ _ _ _ _ c.hq c.hF c.hR hx hP)
  unfold D at hd
  have h₀ : f (ofTable c x) = 0 := row_initial_zero c hn hx
  have he : f (constantTable c e) = constantTable c e := row_constant c hn _
  change f (ofTable c X) = 0 at hX
  change f (ofTable c b) = 0 at hb
  unfold thetaPolynomialTest RationalMap.H RationalMap.K at test
  dsimp only at test
  have eq := congrArg f test
  simp only [map_add,map_mul,map_pow,map_sub,map_ofNat,h₀,hd,he,hX,hb] at eq
  dsimp only
  change 2 * f (ofTable c (evalTable c.q c.F c.R c.S (succ m) (succ c.N) x
    (polyDerivative c.q c.F (succ (succ m)) P))) = constantTable c e
  linear_combination eq

#print axioms initialHom
#print axioms theta_polynomial_initial

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
