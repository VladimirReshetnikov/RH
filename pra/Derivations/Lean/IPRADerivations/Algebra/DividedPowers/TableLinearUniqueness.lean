import IPRADerivations.Algebra.DividedPowers.TableUnitStep
import IPRADerivations.Algebra.DividedPowers.TableInduction
import IPRADerivations.Algebra.DividedPowers.TableLocalMap

/-! # Uniqueness for first-order linear equations on divided-power tables

In the equation D E′ = g E a unit constant term of D suffices.
At each shorter precision a vanishing prefix of E kills the right
side. The unit step then extends the zero prefix by one row. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem table_linear_zero (D E : PTm n) (g : Carrier c)
    (hD : Γ ⊢[PRAAx] entry D zero ≐ coeffUnit c.q c.F c.R c.S)
    (hE : Γ ⊢[PRAAx] entry E zero ≐ coeffZero c.q c.F)
    (h : ofTable c D * slope c E = g * ofTable c E) :
    ofTable (atLength c (succ c.N)) E = 0 := by
  refine (table_pair_induct c E E ?_).1
  intro φ ψ i
  dsimp only
  intro hi he _
  let b := atLength (shifted c φ ψ) i
  have hd := Order.shift_eq hD
  have init := Order.shift_eq hE
  simp only [Syn.shift, subst_entry, subst_coeffUnit, PTm.subst_zero] at hd
  simp only [Syn.shift, subst_entry, subst_coeffZero, PTm.subst_zero] at init
  have eq := congrArg (stepMap c φ ψ i hi) h
  rw [map_mul, map_mul, step_map_table, step_map_slope, step_map_table, he] at eq
  have next := table_unit_step b (Syn.shift D) (Syn.shift E) hd.wk2 init.wk2 he (by simpa using eq)
  exact ⟨next,next⟩

theorem table_linear_eq (T U : PTm n) (g : Carrier c)
    (hT : Γ ⊢[PRAAx] entry T zero ≐ coeffUnit c.q c.F c.R c.S)
    (hU : Γ ⊢[PRAAx] entry U zero ≐ coeffUnit c.q c.F c.R c.S)
    (dT : slope c T = g * ofTable c T) (dU : slope c U = g * ofTable c U) :
    ofTable (atLength c (succ c.N)) T = ofTable (atLength c (succ c.N)) U := by
  let M := succ c.N
  let D := jetUnit c.q c.F c.R c.S M
  let E := jetAdd c.q c.F M T (jetScale c.q c.F M (pred c.q) U)
  have pos := Common.one_le_succ (Γ := Γ) c.N
  have hE : Γ ⊢[PRAAx] entry E zero ≐ coeffZero c.q c.F := by
    refine (jet_add_at _ _ _ _ _ _ pos).eqTrans ?_
    refine (sum_congr _ _ hT ((jet_scale_at _ _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ hU))).eqTrans ?_
    exact coeff_add_inverse _ _ _ (table_modulus_pos c) (coeff_unit_one _ _ _ _ c.hq c.hF c.hR)
  have eq : ofTable c D * slope c E = g * ofTable c E := by
    have len := le_succ_self (Γ := Γ) c.N
    unfold E D
    rw [of_table_unit_long c _ len, _root_.one_mul, slope_add c _ _ _ (le_refl _),
      slope_neg c _ _ (le_refl _), of_table_add_long c _ _ _ len, of_table_neg_long c _ _ len,
      dT, dU, _root_.mul_add, _root_.mul_neg]
  have zero := table_linear_zero c D E g (jet_unit_at_zero _ _ _ _ _ pos) hE eq
  unfold E at zero
  rw [of_table_add_long _ _ _ _ (le_refl _), of_table_neg_long _ _ _ (le_refl _)] at zero
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using zero)

#print axioms table_linear_zero
#print axioms table_linear_eq

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
