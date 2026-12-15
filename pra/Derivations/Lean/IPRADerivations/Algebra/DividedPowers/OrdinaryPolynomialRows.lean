import IPRADerivations.Algebra.DividedPowers.OrdinaryFinite
import IPRADerivations.Algebra.DividedPowers.PolynomialRows

/-! # Specializing a coded polynomial after ordinary evaluation

The same rows used to certify a divided-power identity determine
the ordinary polynomial evaluated at the outer parameter. A ring
map on ordinary jets can then specialize all coefficients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing.PolynomialRows

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open OrdinaryRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {c : TableContext Γ} {A : PTm n} {d : ℕ} {P : Polynomial (Carrier c)}

theorem ordinary_eval (h : PolynomialRows c A d P) (M : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N) (u : PTm n) :
    ofJet (atLength c M) (evalJet c.q c.F c.R c.S (num d) M u A) =
      (P.map (initialJet c M hn)).eval (ofJet (atLength c M) u) := by
  rw [of_jet_finite_of_rows c M hn u A d P.coeff h.row,
    ← finiteValue_eval _ _ d (Polynomial.natDegree_map_le.trans h.degree)]
  apply finiteValue_congr
  intro j _
  rw [Polynomial.coeff_map]

theorem mapped_eval (h : PolynomialRows c A d P) (M : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N) (u : PTm n) {T : Type*} [CommRing T]
    (f : Jet (atLength c M) →+* T) :
    f (ofJet (atLength c M) (evalJet c.q c.F c.R c.S (num d) M u A)) =
      (P.map (f.comp (initialJet c M hn))).eval (f (ofJet (atLength c M) u)) := by
  rw [h.ordinary_eval M hn, Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.eval_map]

#print axioms ordinary_eval
#print axioms mapped_eval

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing.PolynomialRows
