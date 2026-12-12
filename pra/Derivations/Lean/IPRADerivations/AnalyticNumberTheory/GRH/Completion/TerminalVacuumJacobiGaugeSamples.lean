import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayGlobalIncrement

/-! Match the literal Hermitian Jacobi mode to the corresponding
holomorphic Fourier mode with fixed damping. The two original native
observations for the real exponential and the wrapped phase are paid
separately. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeSamples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range subst_remainder)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound product_observation)
open GaussianEulerDecayMesh (observation subst_observation observation_numerator_congr observation_rescale)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TerminalVacuumJacobiGaugeCoordinates (holomorphicIndex phaseCorrection phase_split radialCorrection radialSquare
  subst_holomorphicIndex subst_phaseCorrection subst_radialCorrection subst_radialSquare)
open TerminalVacuumJacobiSummand (sample wave phaseIndex phaseOrder subst_phaseOrder order_positive)
open TerminalVacuumSignedPhaseAdd (phase_product)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def denominator (N e : PTm n) := e*((two*N)*(two*N))

def rotation (p N : PTm n) (i : ZT n) :=
  rootSample p (phaseOrder N) (remainder i (phaseOrder N))

def gauge (p q N c e H : PTm n) (a b : ZT n) :=
  qmul (observation (c*radialCorrection H b) (denominator N e) q) (rotation p N (-phaseCorrection a b))

def holomorphicSample (p q N c e H : PTm n) (a b i : ZT n) :=
  qmul (observation (c*radialSquare N H b i) (denominator N e) q) (rotation p N (holomorphicIndex N a b i))

def budget : PTm n := num 10*(C*C)+two*TerminalVacuumSignedPhaseAdd.budget

ipra_subst denominator
ipra_subst rotation
ipra_subst gauge [ZT.subst_neg]
ipra_subst holomorphicSample
ipra_subst budget [TerminalVacuumSignedPhaseAdd.subst_budget,pw]

theorem denominator_positive (N e : PTm n) (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le one (denominator N e) := by
  have hP := Common.one_le_mul _ _ Common.one_le_two hN
  exact Common.one_le_mul _ _ he (Common.one_le_mul _ _ hP hP)

private theorem shuffle (a b c d : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul a b) (qmul c d) ≐ qmul (qmul a c) (qmul b d) :=
  (qmul_associative (qmul a b) c d).eqSymm.eqTrans
    ((qmul_congr ((qmul_associative a b c).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_commutative b c)).eqTrans (qmul_associative a c b).eqSymm)) (.eqRefl _)).eqTrans
      (qmul_associative (qmul a c) b d))

private theorem radial_product (p N c e H : PTm n) (b i : ZT n)
    (hD : Γ ⊢[PRAAx] le one (denominator N e)) :
    let D := denominator N e
    let W := zabs (wave N b i)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (observation (c*radialCorrection H b) D p) (observation (c*(W*W)) D p))
      (observation (c*radialSquare N H b i) D p) (num 10) (unit p) := by
  intro D W
  let A := c*radialCorrection H b
  let B := c*(W*W)
  let T := c*radialSquare N H b i
  have e : Γ ⊢[PRAAx] A*D+B*D ≐ T*D := by
    change Γ ⊢[PRAAx] A*D+B*D ≐ (c*(W*W+radialCorrection H b))*D
    unfold A B
    ipra_ring
  have read := (observation_numerator_congr _ _ (D*D) p e).eqTrans
    (observation_rescale T D D p hD hD)
  exact distance_symmetric _ _ _ _ (unit_positive p)
    (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) (product_observation p A D B D hD hD))

/-- Applying the actual sampled inverse unitary gauge to one original
mode gives the damped holomorphic mode within an explicit dyadic
radius, uniformly in the signed index and the compact band. -/
theorem sample_comparison (p q N c e H t : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hq : Γ ⊢[PRAAx] le t q) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (gauge p q N c e H a b) (sample p q N c e a b i))
      (holomorphicSample p q N c e H a b i) budget (unit t) := by
  let O := phaseOrder N
  let d₁ := -phaseCorrection a b
  let d₂ := phaseIndex N a b i
  let W := zabs (wave N b i)
  let D := denominator N e
  let A := observation (c*radialCorrection H b) D q
  let B := observation (c*(W*W)) D q
  let X := observation (c*radialSquare N H b i) D q
  let u := rotation p N d₁
  let v := rotation p N d₂
  let Y := rotation p N (holomorphicIndex N a b i)
  have hO := order_positive N hN
  have hD := denominator_positive N e hN he
  have hU := unit_positive (Γ := Γ) t
  have radial := distance_radius_mono_den hU (unit_monotone hq) (radial_product q N c e H b i hD)
  have eIndex : Γ ⊢[PRAAx] ZT.eq (d₁+d₂-holomorphicIndex N a b i) (ZT.ofNat O*ZT.ofNat zero) := by
    ipra_lc [d₁,d₂] ZT.toZ_eq (phase_split (Γ := Γ) N a b i)
  have read := phase_congr p O _ _ _ hO eIndex
  have angle := distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _)
    (phase_product p O t d₁ d₂ hO hp)
  have unitBound (r : ZT n) : Γ ⊢[PRAAx] bounded (rotation p N r) C one :=
    root_sample_bounded p O _ hO (le_of_lt (remainder_range _ _ hO))
  have angles : Γ ⊢[PRAAx] bounded (qmul u v) (C*C) one :=
    bounded_product_one_right (le_refl one) (unitBound d₁) (unitBound d₂)
  have mix := product_distance _ X (qmul u v) Y _ _ _ _ _ hU radial angle angles
    (observation_bound q _ D hD)
  exact distance_congr (shuffle A u B v).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) mix

#print axioms sample_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeSamples
