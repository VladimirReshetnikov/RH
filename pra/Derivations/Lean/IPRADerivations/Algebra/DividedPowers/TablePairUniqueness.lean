import IPRADerivations.Algebra.DividedPowers.TableLinearUniqueness

/-! # Uniqueness for a pair of first-order linear equations

Both equations have the same multiplier D on their derivatives.
A unit constant term of D and zero initial values suffice over
arbitrary modular coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem table_linear_pair_zero (D E F : PTm n) (a b e f : Carrier c)
    (hD : Γ ⊢[PRAAx] entry D zero ≐ coeffUnit c.q c.F c.R c.S)
    (hE : Γ ⊢[PRAAx] entry E zero ≐ coeffZero c.q c.F)
    (hF : Γ ⊢[PRAAx] entry F zero ≐ coeffZero c.q c.F)
    (u : ofTable c D * slope c E = a * ofTable c E + b * ofTable c F)
    (v : ofTable c D * slope c F = e * ofTable c E + f * ofTable c F) :
    let j := ofTable (atLength c (succ c.N))
    j E = 0 ∧ j F = 0 := by
  apply table_pair_induct c
  intro φ ψ i
  dsimp only
  intro hi he hf
  let t := atLength (shifted c φ ψ) i
  have hd := Order.shift_eq hD
  have ie := Order.shift_eq hE
  have if₀ := Order.shift_eq hF
  simp only [Syn.shift, subst_entry, subst_coeffUnit, PTm.subst_zero] at hd
  simp only [Syn.shift, subst_entry, subst_coeffZero, PTm.subst_zero] at ie if₀
  have eq := congrArg (stepMap c φ ψ i hi) u
  have eq' := congrArg (stepMap c φ ψ i hi) v
  simp [step_map_table, step_map_slope, he, hf] at eq eq'
  exact ⟨table_unit_step t (Syn.shift D) (Syn.shift E) hd.wk2 ie.wk2 he eq,
    table_unit_step t (Syn.shift D) (Syn.shift F) hd.wk2 if₀.wk2 hf eq'⟩

#print axioms table_linear_pair_zero

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
