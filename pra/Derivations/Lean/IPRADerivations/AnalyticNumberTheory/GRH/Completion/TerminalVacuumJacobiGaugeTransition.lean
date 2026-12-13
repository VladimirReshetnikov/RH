import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeSnapshot

/-! The two damped Jacobi charts at nested band sizes differ by a
positive exponential factor independent of the point and the mode. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeTransition

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (product_observation)
open GaussianEulerDecayMesh (observation observation_numerator_congr observation_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TerminalVacuumJacobiGaugeCoordinates (radialCorrection radialSquare)
open TerminalVacuumJacobiGaugeSamples (denominator denominator_positive gauge holomorphicSample rotation)
open TerminalVacuumJacobiSummand (order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
local notation "C" => pw (num 3) (num 8)

def radialGap (H J : PTm n) := num 4*monus (J*J) (H*H)
def transition (q N c e H J : PTm n) := observation (c*radialGap H J) (denominator N e) q
def budget : PTm n := C*num 10

ipra_subst radialGap [PTm.subst_monus]
ipra_subst transition
ipra_subst budget [pw]

/-- Inside the smaller band the correction changes by a constant. -/
theorem correction_add (H J : PTm n) (b : ZT n)
    (hb : Γ ⊢[PRAAx] le (zabs b) H) (h : Γ ⊢[PRAAx] le H J) :
    Γ ⊢[PRAAx] radialGap H J + radialCorrection H b ≐ radialCorrection J b := by
  have hB := Common.mul_le_mul hb hb
  have hC := Common.mul_le_mul h h
  unfold radialGap radialCorrection
  ipra_lc 4*natEq (eq_add_of_le (le_trans hB hC))-4*natEq (eq_add_of_le hB)-4*natEq (eq_add_of_le hC)

private theorem rotation_norm (p N : PTm n) (i : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (rotation p N i) C one := by
  have hO := order_positive N hN
  exact root_sample_bounded p _ _ hO (le_of_lt (remainder_range i _ hO))

private theorem radial_product (q N c e H J R S : PTm n)
    (hD : Γ ⊢[PRAAx] le one (denominator N e))
    (read : Γ ⊢[PRAAx] radialGap H J+R ≐ S) :
    let D := denominator N e
    Γ ⊢[PRAAx] distanceBounded
      (qmul (transition q N c e H J) (observation (c*R) D q))
      (observation (c*S) D q) (num 10) (unit q) := by
  intro D
  let A := c*radialGap H J
  let B := c*R
  let T := c*S
  have eq : Γ ⊢[PRAAx] A*D+B*D ≐ T*D := by unfold A B T; ipra_lc 𝔞 c*𝔞 D*natEq read
  have sum := (observation_numerator_congr _ _ (D*D) q eq).eqTrans
    (observation_rescale T D D q hD hD)
  exact distance_symmetric _ _ _ _ (unit_positive q)
    (distance_congr sum (.eqRefl _) (.eqRefl _) (.eqRefl _) (product_observation q A D B D hD hD))

private theorem rotated_product (p q N c e H J R S : PTm n) (i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e)
    (read : Γ ⊢[PRAAx] radialGap H J+R ≐ S) :
    let D := denominator N e
    let z := rotation p N i
    Γ ⊢[PRAAx] distanceBounded
      (qmul (transition q N c e H J) (qmul (observation (c*R) D q) z))
      (qmul (observation (c*S) D q) z) budget (unit q) := by
  intro D z
  let T := transition q N c e H J
  let u := observation (c*R) D q
  let v := observation (c*S) D q
  have core := radial_product q N c e H J R S (denominator_positive N e hN he) read
  have moved := distance_mul_left_one (unit_positive q) (rotation_norm p N i hN) core
  have commute := (qmul_commutative (Γ := Γ) z (qmul T u)).eqTrans (qmul_associative T u z)
  exact distance_congr commute (qmul_commutative z v) (.eqRefl _) (.eqRefl _) moved

/-- Transition between the original literal gauge observations. -/
theorem gauge_overlap (p q N c e H J : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e)
    (hb : Γ ⊢[PRAAx] le (zabs b) H) (h : Γ ⊢[PRAAx] le H J) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (transition q N c e H J) (gauge p q N c e H a b))
      (gauge p q N c e J a b) budget (unit q) :=
  rotated_product p q N c e H J _ _ _ hN he (correction_add H J b hb h)

/-- The same transition applies uniformly to every damped Fourier mode. -/
theorem mode_overlap (p q N c e H J : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e)
    (hb : Γ ⊢[PRAAx] le (zabs b) H) (h : Γ ⊢[PRAAx] le H J) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (transition q N c e H J) (holomorphicSample p q N c e H a b i))
      (holomorphicSample p q N c e J a b i) budget (unit q) := by
  apply rotated_product p q N c e H J _ _ _ hN he
  unfold radialSquare
  ipra_lc natEq (correction_add H J b hb h)

#print axioms gauge_overlap
#print axioms mode_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeTransition
