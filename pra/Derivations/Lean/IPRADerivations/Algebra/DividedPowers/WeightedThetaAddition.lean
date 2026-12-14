import IPRADerivations.Algebra.DividedPowers.CurveThetaAddition
import IPRADerivations.Algebra.DividedPowers.WeightHom

/-! # Theta addition after weighting

Apply the weight homomorphism to the raw identity. In particular
the proof does not need to reconstruct an ordinary coefficient
from its multiple by a factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open Euler TableRing

variable [ModularCoefficients] (c : TableContext Γ)

theorem weighted_theta_addition (w : PTm 2) (t a b r s : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : ∀ X Y, let M := succ c.N
      let W := jetWeights w c.q c.F M t
      Γ ⊢[PRAAx] W (tableMul c.q c.F c.R c.S M X Y) ≐ jetMul c.q c.F c.R c.S M (W X) (W Y)) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let W := jetWeights w c.q c.F M t
    let X := W (sequence readX M H)
    let T := W (sequence readT M H)
    let plus := coeffAdd c.q c.F r s
    let minus := coeffAdd c.q c.F r (coeffScale c.q c.F (pred c.q) s)
    let D := jetRescale c.q c.F c.R c.S M
    let j := ofJet (atLength c M)
    let f z := j (D z T)
    f plus * f minus = f r ^ 2 * f s ^ 2 * den (j (D r X)) (j (D s X)) := by
  intro H M W X T plus minus D j f
  let d := atLength c M
  let φ := weightHom d w t hw hm
  let x := sequence readX M H
  let y := sequence readT M H
  have map (z A : PTm n) : φ (ofTable d (D z A)) = j (D z (W A)) :=
    weight_map_rescale d w t z A
  have h := congrArg φ (curve_theta_addition c a b r s)
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, den, map_sub, map_one, map_mul] at h
  rw [map plus y, map minus y, map r y, map s y, map r x, map s x] at h
  exact h

#print axioms weighted_theta_addition

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
