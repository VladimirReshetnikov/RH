import IPRADerivations.Algebra.DividedPowers.CurvePrimeTheta
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor

/-! # A ramified theta certificate in a divided-power table ring

A denominator of the form 1+ρQ provides the derivative factor.
The correction at h = ρA is represented by the coefficient −4h. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedThetaConstant (q D h : PTm n) :=
  coeffScale q D (pred q) (coeffScale q D two (coeffScale q D two h))
omit [Coefficients] in
ipra_subst ramifiedThetaConstant [subst_coeffScale]

variable [ModularCoefficients]

structure RamifiedThetaData (c : TableContext Γ) (a p ρ α m P e A : PTm n) : Prop where
  initial : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S
  square : constantTable c α ^ 2 = -tableScalar c p
  factor : ∃ M : Carrier c, constantTable c α = constantTable c ρ * M
  correction : constantTable c e = -(4 * constantTable c ρ * constantTable c A)
  test : curveThetaTest c a (coeffZero c.q c.F) α p m P (constantTable c e)
  derivative :
    let H := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
    let x := Foundations.MasterCertificate.sequence readX (succ c.N) H
    let dP := polyDerivative c.q c.F (succ (succ m)) P
    let B := evalTable c.q c.F c.R c.S (succ m) (succ c.N) x dP
    ∃ U : Carrier c, ofTable c B = constantTable c ρ * U

theorem ramified_theta_constant (c : TableContext Γ) (h : PTm n) :
    constantTable c (ramifiedThetaConstant c.q c.F h) = -(4 * constantTable c h) := by
  refine (of_table_const_neg c _).trans ?_
  change -constantTable c (coeffScale c.q c.F two (coeffScale c.q c.F two h)) = _
  rw [constant_table_two, constant_table_two]
  ring

theorem ramified_theta_data (c : TableContext Γ) (p ρ α B a m P Q h A : PTm n)
    (sq : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
      coeffScale c.q c.F (pred c.q) (coeffScale c.q c.F p (coeffUnit c.q c.F c.R c.S)))
    (speed : Γ ⊢[PRAAx] α ≐ coeffMul c.q c.F c.R c.S ρ B)
    (hh : Γ ⊢[PRAAx] h ≐ coeffMul c.q c.F c.R c.S ρ A)
    (initial : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (den : let N := succ (succ (succ m))
      Γ ⊢[PRAAx] P ≐ jetAdd c.q c.F N (jetUnit c.q c.F c.R c.S N)
        (jetAct c.q c.F c.R c.S N ρ Q))
    (test : curveThetaTest c a (coeffZero c.q c.F) α p m P (-(4 * constantTable c h))) :
    RamifiedThetaData c a p ρ α m P (ramifiedThetaConstant c.q c.F h) A := by
  have corr := ramified_theta_constant c h
  refine ⟨initial, ?_, ⟨constantTable c B, ?_⟩, ?_, ?_, ?_⟩
  · rw [_root_.pow_two, ← constant_table_mul, constant_table_congr c sq]
    exact of_table_const_neg c _
  · exact (constant_table_congr c speed).trans (constant_table_mul c _ _)
  · rw [corr,constant_table_congr c hh,constant_table_mul,_root_.mul_assoc]
  · rw [corr]
    exact test
  · exact ⟨_,table_derivative_factor c _ (succ m) P ρ Q den⟩

#print axioms ramified_theta_constant
#print axioms ramified_theta_data

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
