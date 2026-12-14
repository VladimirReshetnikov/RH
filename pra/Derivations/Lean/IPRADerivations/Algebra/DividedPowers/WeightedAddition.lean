import IPRADerivations.Algebra.DividedPowers.WeightHom
import IPRADerivations.Algebra.DividedPowers.CurveAddition

/-! # Transport Euler addition through degree weights

The only product hypothesis concerns two arbitrary input tables.
Apply it through the ring map to both numerators at once. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open Euler TableRing

omit [Coefficients] in
private theorem transport {A B T : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (r s u : T) (a : A) (x y : T → A) (a' : B) (x' y' : T → B)
    (ha : f a = a') (hx : ∀ z, f (x z) = x' z) (hy : ∀ z, f (y z) = y' z)
    (h : den (x r) (x s) ^ 2 * x u = numX a (x r) (y r) (x s) (y s) ∧
      den (x r) (x s) ^ 3 * y u = numY a (x r) (y r) (x s) (y s)) :
    den (x' r) (x' s) ^ 2 * x' u = numX a' (x' r) (y' r) (x' s) (y' s) ∧
    den (x' r) (x' s) ^ 3 * y' u = numY a' (x' r) (y' r) (x' s) (y' s) := by
  have p := congrArg f h.1
  have q := congrArg f h.2
  simp only [den, numX, numY, map_pow, map_mul, map_add, map_sub, map_one, map_ofNat, ha, hx, hy] at p q
  exact ⟨p,q⟩

variable [ModularCoefficients] (c : TableContext Γ)

theorem weighted_addition (w : PTm 2) (t a b r s : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : ∀ X Y, let M := succ c.N
      let W := jetWeights w c.q c.F M t
      Γ ⊢[PRAAx] W (tableMul c.q c.F c.R c.S M X Y) ≐ jetMul c.q c.F c.R c.S M (W X) (W Y)) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let W := jetWeights w c.q c.F M t
    let X := W (sequence readX M H)
    let Y := W (sequence readY M H)
    let D := jetRescale c.q c.F c.R c.S M
    let A := jetConst c.q c.F M a
    let u := coeffAdd c.q c.F r s
    let j := ofJet (atLength c M)
    let x z := j (D z X)
    let y z := j (D z Y)
    den (x r) (x s) ^ 2 * x u = numX (j A) (x r) (y r) (x s) (y s) ∧
    den (x r) (x s) ^ 3 * y u = numY (j A) (x r) (y r) (x s) (y s) := by
  intro H M W X Y D A u j x y
  let d := atLength c M
  let v := ofTable d
  let x₀ := sequence readX M H
  let y₀ := sequence readY M H
  exact transport (weightHom d w t hw hm) r s u (v A) (fun z => v (D z x₀)) (fun z => v (D z y₀))
    (j A) x y (weight_map_const d w t a hw)
    (fun z => weight_map_rescale d w t z x₀) (fun z => weight_map_rescale d w t z y₀)
    (curve_addition c a b r s)

#print axioms weighted_addition

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
