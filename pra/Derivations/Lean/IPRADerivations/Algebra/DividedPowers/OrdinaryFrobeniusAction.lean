import IPRADerivations.Algebra.DividedPowers.CubicFrobenius
import IPRADerivations.Algebra.DividedPowers.OrdinaryCubic
import IPRADerivations.Algebra.DividedPowers.OrdinaryPolynomialRows
import IPRADerivations.Algebra.DividedPowers.OrdinaryRationalResidue
import IPRADerivations.Algebra.DividedPowers.PolynomialMapAction

/-! # Specializing an outer polynomial action at a Frobenius power

Evaluate the same three tables as in the characteristic-zero motion
test. In the target the denominator is one and the only correction
to the vertical power is a multiple of the horizontal power. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients TableRing RationalMap

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ) {p ℓ ν r m : ℕ}

theorem frobenius_action (a A B C : PTm n) {T : Type*} [CommRing T]
    (F : Jet (atLength c (succ c.N)) →+* T) (b : T)
    (hp : p.Prime) (char : (p : T) = 0) (degree : 2*r+1 = ν) (power : ν = p^ℓ)
    (hd : Γ ⊢[PRAAx] le one c.N) (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    {V P D : Polynomial (Carrier c)}
    (ra : PolynomialRows c A (m+1) V) (rb : PolynomialRows c B (m+1) (P ^ 2))
    (rc : PolynomialRows c C (m+1) (P * D))
    (shape :
      let G := F.comp (initialJet c (succ c.N) hd)
      let e := F (constant (atLength c (succ c.N)) a)
      V.map G = Polynomial.C (b^2) * Polynomial.X^ν ∧ P.map G = 1 ∧
        D.map G = Polynomial.C b * H (Polynomial.C e) Polynomial.X ^ r) :
    let N := succ c.N
    let j := ofJet (atLength c N)
    let y := F (j (indeterminateJet c.q c.F c.R c.S N))
    let x := F (j (cubicIteration c.q c.F c.R c.S c.N a c.N))
    ∃ w : T, F (j (polynomialMapAction c.q c.F c.R c.S c.N a (num m) A B C)) =
      b*y^ν + w*x^ν := by
  intro N j y x
  let s := atLength c N
  let e := F (constant s a)
  let U := cubicIteration c.q c.F c.R c.S c.N a c.N
  let E := evalJet c.q c.F c.R c.S (num (m+1)) N U
  let I := inverseUnit c.q c.F c.R c.S N (E B)
  let L := inverseTwo c.q c.F c.R c.S N
  obtain ⟨v, q, h⟩ := shape
  have va : F (j (E A)) = b^2*x^ν := by
    rw [ra.mapped_eval N hd U F, v]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rfl
  have vb : F (j (E B)) = 1 := by
    rw [rb.mapped_eval N hd U F, Polynomial.map_pow, q, _root_.one_pow, Polynomial.eval_one]
  have vc : F (j (E C)) = b * H e x ^ r := by
    rw [rc.mapped_eval N hd U F, Polynomial.map_mul, q, h, _root_.one_mul]
    simp only [H, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat]
    rfl
  have init := cubic_iteration_initial c.q c.F c.R c.S c.N a c.N (table_modulus_pos c)
  have eb : Γ ⊢[PRAAx] entry (E B) zero ≐ coeffUnit c.q c.F c.R c.S :=
    eval_jet_unit_at_zero _ _ _ _ _ _ _ _ c.hq c.hF c.hR init hB
  have hi : F (j I) * F (j (E B)) = 1 := by
    rw [← map_mul, inverse_unit s (E B) (Common.one_le_succ _) eb, map_one]
  rw [vb, _root_.mul_one] at hi
  have hl : F (j L) * 2 = 1 := by
    rw [← map_ofNat F, ← map_mul, inverse_two s odd, map_one]
  have curve : y^2 + e*x*y = x + x^3 := by
    simp only [y, e, x, ← map_pow, ← map_add, ← map_mul]
    exact congrArg F (ordinary_cubic c a)
  have second := prime_power_second_coordinate (b := b) (c := b^2) hp char degree power curve
  refine ⟨F (j L) * (b*e^ν - e*b^2), ?_⟩
  change F (ofJet s (rationalAction c.q c.F c.R c.S c.N a U (E A) (E B) (E C))) = _
  rw [of_jet_rational_action c, map_mul, map_sub, map_mul, map_pow, map_mul, map_add, map_mul,
    map_ofNat, map_mul, map_mul, map_mul, hi, _root_.one_pow, _root_.one_mul, _root_.one_mul,
    va, vc]
  change F (j L) * (b * H e x ^ r * (2*y + e*x) - e*(b^2*x^ν)) = _
  rw [second, _root_.mul_add, ← _root_.mul_assoc, ← _root_.mul_assoc, hl, _root_.one_mul,
    ← _root_.mul_assoc]

#print axioms frobenius_action

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
