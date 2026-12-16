import IPRADerivations.Algebra.DividedPowers.FormalAdditivityFacts
import IPRADerivations.Algebra.DividedPowers.MultipleOrigin
import IPRADerivations.Algebra.DividedPowers.OrdinaryCubic
import IPRADerivations.Algebra.FiniteSeries.CubicOrder
import IPRADerivations.Algebra.FiniteSeries.CubicInitial

/-! # The formal point and its multiples in the jet ring

Inputs of `near_step` for the point iteration of the formal point
`P = (U, T)` at length `N + 1`:

* `formal_eta`: `U = T u₁` and `η(P) = 2T + aU = T v` with `v` a unit (modulus
  `2h + 1`, `N ≥ 1`), from `U` vanishing below row two.
* `point_x_initial`: every multiple has first coordinate with no constant term.
* `point_curve`: every multiple lies on the curve. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients TableRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- `η` of the formal point is `T` times a unit. -/
theorem formal_eta (a h : PTm n) (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h)) (hN : Γ ⊢[PRAAx] le one c.N) :
    let b := atLength c (succ c.N)
    let T := ofJet b (indeterminateJet c.q c.F c.R c.S (succ c.N))
    let U := ofJet b (cubicIteration c.q c.F c.R c.S c.N a c.N)
    ∃ u₁ v : Jet b, U = T * u₁ ∧ 2 * T + constant b a * U = T * v ∧ IsUnit v := by
  intro b T U
  have pos := table_modulus_pos c
  have hb : Γ ⊢[PRAAx] le one (succ c.N) := Common.one_le_succ c.N
  let Uj := cubicIteration c.q c.F c.R c.S c.N a c.N
  have h0 : Γ ⊢[PRAAx] entry Uj zero ≐ coeffZero c.q c.F := cubic_iteration_initial _ _ _ _ _ _ _ pos
  have f1 := indeterminate_factor b Uj h0
  have h1N : Γ ⊢[PRAAx] lt one (succ c.N) := Common.lt_succ_of_le hN
  have h1 : Γ ⊢[PRAAx] entry (lowerJet (succ c.N) Uj) zero ≐ coeffZero c.q c.F :=
    (lower_jet_at _ _ _ (Common.lt_succ_of_le (zero_le _))).eqTrans
      (jet_vanish_at _ _ _ _ _ _ (cubic_iteration_order _ _ _ _ _ _ _ pos) h1N (le_refl two))
  have f2 := indeterminate_factor b (lowerJet (succ c.N) Uj) h1
  obtain ⟨i2, hi2⟩ := (two_unit b h hq).exists_left_inv
  let U₂ := ofJet b (lowerJet (succ c.N) (lowerJet (succ c.N) Uj))
  have eU : U = U₂ * T * T := by
    change ofJet b Uj = _
    rw [f1, f2]
  refine ⟨ofJet b (lowerJet (succ c.N) Uj), 2 * (1 - T * (-(i2 * constant b a * U₂))), ?_, ?_, ?_⟩
  · change ofJet b Uj = _
    rw [f1]; ring
  · rw [eU]
    linear_combination (-(constant b a) * U₂ * T ^ 2) * hi2
  · exact (two_unit b h hq).mul (one_sub_indeterminate_unit b hb _)

/-- Every multiple of the formal point has first coordinate with no constant term. -/
theorem point_x_initial (a j : PTm n) :
    Γ ⊢[PRAAx] entry (fstT (pointIteration c.q c.F c.R c.S (succ c.N) a
      (cubicIteration c.q c.F c.R c.S c.N a c.N) (indeterminateJet c.q c.F c.R c.S (succ c.N)) j)) zero ≐
        coeffZero c.q c.F := by
  have pos := table_modulus_pos c
  have h0 : Γ ⊢[PRAAx] entry (cubicIteration c.q c.F c.R c.S c.N a c.N) zero ≐ coeffZero c.q c.F :=
    cubic_iteration_initial _ _ _ _ _ _ _ pos
  have hs := (multiple_x_origin c a (pred j)).2
  ipra_cases (zero_or_succ j) as [z,s] with [h0,hs]
  · ipra_rw [z,point_iteration_zero,fst_pair] using [subst_entry,subst_pointIteration]
    exact h0
  · ipra_rw [s] using [subst_entry,subst_pointIteration]
    exact hs

/-- Every multiple of the formal point lies on the curve. -/
theorem point_curve (a m : PTm n) :
    let b := atLength c (succ c.N)
    let Q := pointIteration c.q c.F c.R c.S (succ c.N) a (cubicIteration c.q c.F c.R c.S c.N a c.N)
      (indeterminateJet c.q c.F c.R c.S (succ c.N)) m
    ofJet b (sndT Q) ^ 2 + constant b a * ofJet b (fstT Q) * ofJet b (sndT Q) =
      ofJet b (fstT Q) + ofJet b (fstT Q) ^ 3 := by
  intro b Q
  exact ((motion_iff b a _ _ _ _ m).mp (multiple_motion c a m)).1

#print axioms formal_eta
#print axioms point_x_initial
#print axioms point_curve

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
