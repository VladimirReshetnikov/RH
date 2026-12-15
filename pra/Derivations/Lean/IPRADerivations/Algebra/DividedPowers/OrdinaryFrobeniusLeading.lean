import IPRADerivations.Algebra.DividedPowers.OrdinaryFrobeniusAction
import IPRADerivations.Algebra.DividedPowers.OrdinaryLeadingPower
import IPRADerivations.Algebra.FiniteSeries.CubicOrder
import IPRADerivations.Algebra.FiniteSeries.JetMapSums

/-! # The projected outer action through its leading row

Reduction is a coefficient map on jets of any precision. The
horizontal term has order at least twice the Frobenius degree. -/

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

theorem frobenius_leading (t : TableContext Γ) (f : PTm 2) (x a A B C b : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S t.q t.F t.R t.S x)
    (hp : p.Prime) (char : (p : Jet (atLength t (succ c.N))) = 0)
    (degree : 2*r+1 = ν) (power : ν = p^ℓ)
    (unit : Γ ⊢[PRAAx] coeffMul t.q t.F t.R t.S (coeffUnit t.q t.F t.R t.S) b ≐ b)
    (hd : Γ ⊢[PRAAx] le one c.N) (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    {V P D : Polynomial (Carrier c)}
    (ra : PolynomialRows c A (m+1) V) (rb : PolynomialRows c B (m+1) (P ^ 2))
    (rc : PolynomialRows c C (m+1) (P * D))
    (shape :
      let N := succ c.N
      let F := jetMapHom (atLength c N) t f x hom
      let G := F.comp (initialJet c N hd)
      let e := F (constant (atLength c N) a)
      let u := constant (atLength t N) b
      V.map G = Polynomial.C (u^2) * Polynomial.X^ν ∧ P.map G = 1 ∧
        D.map G = Polynomial.C u * H (Polynomial.C e) Polynomial.X ^ r) :
    let N := succ c.N
    let Z := polynomialMapAction c.q c.F c.R c.S c.N a (num m) A B C
    Γ ⊢[PRAAx] jetVanish t.q t.F N (jetMap f N x Z) (num ν) ⋏
      (lt (num ν) N ⟶ entry (jetMap f N x Z) (num ν) ≐ b) := by
  intro N Z
  let s := atLength c N
  let u := atLength t N
  let F := jetMapHom s t f x hom
  let U := cubicIteration c.q c.F c.R c.S c.N a c.N
  have pos : 0 < ν := power.symm ▸ Nat.pow_pos hp.pos
  have ord := cubic_iteration_order c.q c.F c.R c.S c.N a c.N (table_modulus_pos c)
  refine leading_of_power_error u (jetMap f N x Z) b (jetMap f N x U) pos
    (jet_map_action_fixed _ _ _ _ _ _ _ _ _ _ _ _ hom (inverse_two_product_fixed s _))
    unit (jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom ord) ?_
  obtain ⟨w, eq⟩ := frobenius_action c a A B C F (constant u b)
    hp char degree power hd odd hB ra rb rc shape
  refine ⟨w, ?_⟩
  rw [← jetMapHom_indeterminate s t f x hom]
  exact eq

#print axioms frobenius_leading

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
