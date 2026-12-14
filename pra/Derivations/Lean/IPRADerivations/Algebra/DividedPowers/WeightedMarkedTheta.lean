import IPRADerivations.Algebra.DividedPowers.CurveMarkedTheta
import IPRADerivations.Algebra.DividedPowers.OrdinaryConstants
import IPRADerivations.Algebra.DividedPowers.PointUnit
import IPRADerivations.Algebra.DividedPowers.WeightHom

/-! # Transfer the marked theta comparison to ordinary coefficients

At relative speed r the difference in the shifts can be placed
entirely in one Gaussian. Apply the weights at the common scale
only after making this choice. This avoids cancelling any powers
of the prime from the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open Coefficients TableRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem TableRing.gaussian_zero :
    ofTable (atLength c (succ c.N))
      (gaussian c.q c.F c.R c.S (succ c.N) (coeffZero c.q c.F)) = 1 := by
  let M := succ c.N
  let z := coeffZero c.q c.F
  have pos := Common.one_le_succ (Γ := Γ) c.N
  have lin : ofTable c (jetMonomial c.q c.F M one z) = 0 :=
    (of_table_congr c (jet_monomial_zero _ _ _ _)).trans
      ((of_table_sequence_long c _ M _ (le_succ_self _)).trans (of_table_zero c))
  refine table_linear_eq c _ (jetUnit c.q c.F c.R c.S M) 0
    (gaussian_initial _ _ _ _ _ _ pos) (jet_unit_at_zero _ _ _ _ _ pos) ?_ ?_
  · rw [slope_gaussian,lin,neg_zero]
  · simp [slope_unit c M (le_refl _)]

namespace OrdinaryRing

theorem weighted_marked_theta (w : PTm 2) (w₀ a A t r : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w zero w₀ ≐ one)
    (hm : ∀ X Y, let M := succ c.N
      let W := jetWeights w c.q c.F M w₀
      Γ ⊢[PRAAx] W (tableMul c.q c.F c.R c.S M X Y) ≐ jetMul c.q c.F c.R c.S M (W X) (W Y))
    (change : Marked.Change (constantTable c a) (constantTable c A)
      (constantTable c t) (constantTable c r)) :
    let M := succ c.N
    let b := atLength c M
    let W := jetWeights w c.q c.F M w₀
    let H i := curveHistory c.q c.F c.R c.S i (coeffZero c.q c.F) c.N
    let T i := W (sequence readT M (H i))
    let X := W (sequence readX M (H a))
    let G := W (gaussian c.q c.F c.R c.S M t)
    let j := ofJet b
    j (jetRescale c.q c.F c.R c.S M r (T A)) ^ 2 =
      (j (T a) * j G)^2 * (1 + constant b t * j X) := by
  intro M b W H T X G j
  let u := coeffUnit c.q c.F c.R c.S
  let z := coeffZero c.q c.F
  let m := coeffMul c.q c.F c.R c.S u r
  let D := jetRescale c.q c.F c.R c.S M
  let φ := weightHom b w w₀ hw hm
  have map (s Y : PTm n) : φ (ofTable b (D s Y)) = j (D s (W Y)) :=
    weight_map_rescale b w w₀ s Y
  have source (Y : PTm n) : φ (ofTable b (D u Y)) = j (W Y) :=
    (map u Y).trans (rescale_unit_class b _)
  have target (Y : PTm n) : φ (ofTable b (D m Y)) = j (D r (W Y)) :=
    (map m Y).trans ((of_jet_congr b
      (jet_rescale_comp c.q c.F c.R c.S M u r (W Y) c.hq c.hF c.hR)).trans (rescale_unit_class b _))
  have ct : φ (constantTable b t) = constant b t := weight_map_const b w w₀ t hw
  have raw := curve_marked_theta c a z A z t r u t z change (by
    unfold u z
    rw [constant_table_one, constant_table_zero]
    ring)
  dsimp only at raw
  rw [gaussian_zero c,_root_.mul_one] at raw
  have eq := congrArg φ raw
  rw [map_pow,map_mul,map_pow,map_mul,map_add,map_one,map_mul,
    target,source,source,ct] at eq
  exact eq

#print axioms TableRing.gaussian_zero
#print axioms weighted_marked_theta

end OrdinaryRing
end LeanProofs.IPRA.Algebra.DividedPowers
