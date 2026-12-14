import IPRADerivations.Algebra.DividedPowers.CurveRationalMap
import IPRADerivations.Algebra.DividedPowers.WeightedVelocity

/-! # Transport a certified rational map to the ordinary jet ring

After weighting the derivative tables, the two cleared equations use
ordinary convolution and the same rescaling of the argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open TableRing

variable [ModularCoefficients] (c : TableContext Γ)

theorem weighted_rational_map (w : PTm 2) (t a b z A B C : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : ∀ X Y, let M := succ c.N
      let W := jetWeights w c.q c.F M t
      Γ ⊢[PRAAx] W (tableMul c.q c.F c.R c.S M X Y) ≐ jetMul c.q c.F c.R c.S M (W X) (W Y))
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (ids : curveMapIdentities c a b z A B C) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let W := jetWeights w c.q c.F M t
    let X := W (sequence readX M H)
    let Y := W (sequence readY M H)
    let D := jetRescale c.q c.F c.R c.S M z
    let j := ofJet (atLength c M)
    let e := j (jetConst c.q c.F M a)
    j (W B) * j (D X) = j (W A) ∧
      j (W B) ^ 2 * (2 * j (D Y) + e * j (D X)) = j (W C) * (2 * j Y + e * j X) := by
  intro H M W X Y D j e
  let d := atLength c M
  let f := weightHom d w t hw hm
  let x := sequence readX M H
  let y := sequence readY M H
  obtain ⟨u,v⟩ := curve_rational_map c a b z A B C hA hB ids
  have hx := congrArg f u
  have hv := congrArg f v
  rw [map_mul] at hx
  rw [map_mul, map_pow, map_mul] at hv
  refine ⟨?_, ?_⟩
  · exact (congrArg (j (W B) * ·) (weight_map_rescale d w t z x).symm).trans hx
  · exact (congrArg (j (W B) ^ 2 * ·)
      (weight_map_velocity_rescale d w t a z x y hw hm).symm).trans
      (hv.trans (congrArg (j (W C) * ·) (weight_map_velocity d w t a x y hw hm)))

#print axioms weighted_rational_map

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
