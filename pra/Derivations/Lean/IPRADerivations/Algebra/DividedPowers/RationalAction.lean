import IPRADerivations.Algebra.DividedPowers.OrdinaryRationalMap
import IPRADerivations.Algebra.DividedPowers.OrdinaryPoint

/-! # Recover a polynomial action from two cleared equations

The inverse of B is computed before substitution. Evaluation at Y
carries it to an inverse of the evaluated denominator. Consequently
neither the rescaling factor nor the first coordinate needs an
inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients
open TableRing (atLength)

private theorem solve_rational {R : Type} [CommRing R] {I H a x y X Y A B C : R}
    (hi : I * B = 1) (hh : H * 2 = 1) (hx : B * X = A)
    (hv : B ^ 2 * (2 * Y + a * X) = C * (2 * y + a * x)) :
    H * (I ^ 2 * (C * (2 * y + a * x)) - a * (I * A)) = Y := by
  rw [← hx, ← hv, ← _root_.mul_assoc I, hi, _root_.one_mul, ← _root_.mul_assoc,
    ← _root_.mul_pow, hi, _root_.one_pow, _root_.one_mul, add_sub_cancel_right,
    ← _root_.mul_assoc, hh, _root_.one_mul]

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem rational_action_under_evaluation (a X Y U z A B C : PTm n)
    (hd : Γ ⊢[PRAAx] le one c.N)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)
    (recover : Γ ⊢[PRAAx] X ≐ evalJet c.q c.F c.R c.S c.N (succ c.N) Y U)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (h :
      let N := succ c.N
      let j := ofJet (atLength c N)
      let e := j (jetConst c.q c.F N a)
      let E P := j (evalJet c.q c.F c.R c.S c.N N Y P)
      let D P := j (jetRescale c.q c.F c.R c.S N z P)
      E B * D X = E A ∧ E B ^ 2 * (2 * D Y + e * D X) = E C * (2 * j Y + e * j X)) :
    Γ ⊢[PRAAx] jetRescale c.q c.F c.R c.S (succ c.N) z Y ≐
      evalJet c.q c.F c.R c.S c.N (succ c.N) Y (rationalAction c.q c.F c.R c.S c.N a U A B C) := by
  let b := atLength c (succ c.N)
  let f := evaluation c Y low
  let g := rationalAction c.q c.F c.R c.S c.N a U A B C
  have hi := congrArg f (inverse_unit b B (Common.one_le_succ c.N) hB)
  have hh := congrArg f (inverse_two b odd)
  rw [map_mul, map_one] at hi
  rw [map_mul, map_ofNat, map_one] at hh
  have hu : f (ofJet b U) = ofJet b X := of_jet_congr b recover.eqSymm
  refine (of_jet_exact b (reduce_evaluation c Y g) (reduce_rescale b z Y) ?_).eqSymm
  change f (ofJet b (rationalAction c.q c.F c.R c.S c.N a U A B C)) = _
  rw [of_jet_rational_action c]
  dsimp only [f, b] at hu ⊢
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, evaluation_const,
    evaluation_indeterminate c Y low hd, hu]
  exact solve_rational hi hh h.1 h.2

#print axioms rational_action_under_evaluation

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
