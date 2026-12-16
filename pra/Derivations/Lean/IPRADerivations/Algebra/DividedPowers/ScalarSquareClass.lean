import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.Algebra.DividedPowers.ScalarImaginaryUnit
import IPRADerivations.Algebra.PolynomialWords.QuadraticLog
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveLogLift

/-! # Square classes of scalar units in a coefficient algebra

A root of a nonsquare gives a root of the lifted primitive seed.
Its powers, corrected by scalar units, then give roots of all units.
The exponent and modulus can both be arithmetic terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_log_negative)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {c : TableContext Γ} {p k : PTm n}

def RepresentedSquare (c : TableContext Γ) (x : Carrier c) : Prop :=
  ∃ z : PTm n, FixedCoefficient c z ∧ constantTable c z ^ 2 = x

namespace RepresentedSquare

theorem scale {x : Carrier c} (h : RepresentedSquare c x) (a : PTm n) :
    RepresentedSquare c (x * (tableScalar c a * tableScalar c a)) := by
  obtain ⟨z, fixed, eq⟩ := h
  refine ⟨_, fixed.scale a, ?_⟩
  rw [constant_table_scale, mul_pow, eq]
  ring

theorem cancel {x : Carrier c} {a : PTm n}
    (h : RepresentedSquare c (x * (tableScalar c a * tableScalar c a)))
    (hp : Γ ⊢[PRAAx] prime p) (hq : c.q = pw p k)
    (hk : Γ ⊢[PRAAx] le one k) (ha : Γ ⊢[PRAAx] neg (dvd p a)) :
    RepresentedSquare c x := by
  have inv := prime_power_inverse p k a hp hk ha
  rw [← hq] at inv
  have unit := table_scalar_inverse c _ _ inv
  convert h.scale (primePowerInverse p k a) using 1
  rw [show ∀ a b : Carrier c, x * (a*a) * (b*b) = x * (a*b)^2 from fun a b => by ring, unit]
  ring

theorem power {a : PTm n} (h : RepresentedSquare c (tableScalar c a))
    (hn : Γ ⊢[PRAAx] le one c.N) (i : PTm n) : RepresentedSquare c (tableScalar c (pw a i)) := by
  obtain ⟨z, _, root⟩ := h
  have eq := constant_power_exact c z _ 2 hn ((FixedCoefficient.unit c).scale a) root
  refine ⟨_, FixedCoefficient.power c z i, ?_⟩
  rw [← constant_table_power_two]
  apply constant_table_congr
  refine (coeff_power_mul _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm.eqTrans ?_
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) (mul_comm i two)).eqTrans ?_
  refine (coeff_power_mul _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans ?_
  exact (coeff_power_congr _ _ _ _ eq (.eqRefl _)).eqTrans
    (coeff_scalar_power _ _ _ _ _ _ c.hq c.hF c.hR)

theorem primitive {b : PTm n} (h : RepresentedSquare c (-tableScalar c b))
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hq : c.q = pw p k)
    (hk : Γ ⊢[PRAAx] le one k) (ns : Γ ⊢[PRAAx] noRoot p b) :
    RepresentedSquare c (tableScalar c (teichmullerPower p k (primitiveSeed p))) := by
  let G := teichmullerPower p k (primitiveSeed p)
  let a := pred (pw p k) * b
  let e := primitiveLog p a
  let u := pw a (half (pw p (pred k)))
  have log := noRoot_log_negative p k b hp hk ns
  have lift := primitive_log_lift p k a hp odd hk log.andE₁
  have split := odd_power_square G e log.andE₂
  have eq : tableScalar c (G * (pw G (half e) * pw G (half e))) = tableScalar c (a * (u*u)) := by
    apply table_scalar_residue
    rw [hq]
    exact (congrAp2 remF split.eqSymm (.eqRefl _)).eqTrans lift
  have sign : tableScalar c a = -tableScalar c b := by
    unfold a
    rw [← hq, table_scalar_mul, table_scalar_neg_one, neg_one_mul]
  have unit : Γ ⊢[PRAAx] neg (dvd p G) :=
    prime_not_dvd_power _ _ _ hp (primitive_seed_unit p hp).andE₂
  refine cancel (a := pw G (half e)) ?_ hp hq hk (prime_not_dvd_power _ _ _ hp unit)
  rw [← table_scalar_mul, ← table_scalar_mul, eq, table_scalar_mul, sign, table_scalar_mul c u u]
  exact h.scale u

theorem all_units {b : PTm n} (h : RepresentedSquare c (-tableScalar c b))
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hq : c.q = pw p k)
    (hk : Γ ⊢[PRAAx] le one k) (hn : Γ ⊢[PRAAx] le one c.N)
    (ns : Γ ⊢[PRAAx] noRoot p b) {x : PTm n} (hx : Γ ⊢[PRAAx] neg (dvd p x)) :
    RepresentedSquare c (tableScalar c x) := by
  have root := (h.primitive hp odd hq hk ns).power hn (primitiveLog p x)
  have lift := primitive_log_lift p k x hp odd hk hx
  rw [← hq] at lift
  rw [table_scalar_residue c lift, table_scalar_mul, table_scalar_mul] at root
  exact root.cancel hp hq hk (prime_not_dvd_power _ _ _ hp hx)

theorem negative_ratio {b : PTm n} (h : RepresentedSquare c (tableScalar c b))
    (hp : Γ ⊢[PRAAx] prime p) (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (hq : c.q = pw p k)
    (hk : Γ ⊢[PRAAx] le one k) (hn : Γ ⊢[PRAAx] le one c.N)
    (ns : Γ ⊢[PRAAx] noRoot p b) {x y : PTm n}
    (hx : Γ ⊢[PRAAx] neg (dvd p x)) (hy : Γ ⊢[PRAAx] neg (dvd p y)) :
    ∃ w : PTm n, FixedCoefficient c w ∧ tableScalar c x * constantTable c w ^ 2 = -tableScalar c y := by
  let i := primitiveQuarter p k
  let j := primePowerInverse p k x
  have hi := scalar_quarter c hp mod4 hq hk
  have inv := prime_power_inverse p k x hp hk hx
  rw [← hq] at inv
  have unit : tableScalar c x * tableScalar c j = 1 := table_scalar_inverse c _ _ inv
  have negRoot := h.scale i
  rw [← _root_.pow_two, hi, mul_neg_one] at negRoot
  obtain ⟨z, fixed, sq⟩ := negRoot.all_units hp (quarter_prime_bounds p hp mod4).andE₁ hq hk hn ns
    (prime_not_dvd_mul (a := x) (b := y) hp hx hy)
  refine ⟨_, (fixed.scale j).scale i, ?_⟩
  rw [constant_table_scale, constant_table_scale, mul_pow, mul_pow, sq, table_scalar_mul, hi]
  linear_combination -(tableScalar c x * tableScalar c j + 1) * tableScalar c y * unit

#print axioms negative_ratio
#print axioms primitive
#print axioms all_units

end RepresentedSquare

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
