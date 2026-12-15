import IPRADerivations.Algebra.DividedPowers.TableScalarUnits
import IPRADerivations.Algebra.DividedPowers.InitialPolynomialRows
import IPRADerivations.Algebra.SimpleResiduePresentation

/-! # Realize a simple algebraic residue presentation at variable precision

The polynomial root is lifted first. Each denominator nonzero at
the selected residue remains a unit at this lift, so evaluation
extends to the entire coefficient ring. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open Polynomial

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ) {p : ℕ} {k : PTm n} {L : Type*} [CommRing L] {π : L →+* ZMod p}

theorem table_simple_lift (hp : p.Prime) (hq : c.q = pw (num p) k)
    (hk : Γ ⊢[PRAAx] le one k) (s : SimpleResiduePresentation π) :
    ∃ (φ : L →+* Carrier c) (x : PTm n), φ s.gen = tableScalar c x := by
  haveI : Fact p.Prime := ⟨hp⟩
  let a : ℤ := (π s.gen).val
  have digit : (a : ZMod p) = π s.gen := by
    unfold a
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have root := (s.residue_eval digit s.relation).trans (by rw [s.root, map_zero])
  have simple : (↑(s.relation.derivative.eval a) : ZMod p) ≠ 0 := by
    rw [s.residue_eval digit]
    exact s.simple
  obtain ⟨x, t, hx, ht⟩ := table_hensel c hp hq hk _ a root simple
  have units (B : ℤ[X]) (hb : π (aeval s.gen B) ≠ 0) : IsUnit (aeval (tableScalar c x) B) := by
    rw [ht]
    exact unit_polynomial_value c hp hq a B (fun h => hb ((s.residue_eval digit B).symm.trans h)) t
  obtain ⟨φ, gen⟩ := s.lift hx units
  exact ⟨φ, x, gen⟩

theorem table_simple_parameter (hp : p.Prime) (hq : c.q = pw (num p) k)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one c.N)
    (s : SimpleResiduePresentation π) (v : L) :
    ∃ (φ : L →+* Carrier c) (a : PTm n), φ v = constantTable c a := by
  obtain ⟨τ, _, _⟩ := table_simple_lift c hp hq hk s
  obtain ⟨a, ha⟩ := initial_code c hd (τ v)
  exact ⟨(initialHom c hd).comp τ, a, ha.symm⟩

#print axioms table_simple_lift
#print axioms table_simple_parameter

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
