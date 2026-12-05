import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealWeightStep
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDifference

/-! The real divided difference of an original Dirichlet row equals
the negative log-weighted row up to the explicit two-term error. -/

set_option autoImplicit false
set_option maxHeartbeats 675000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealDirichletStep

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimeFactor (primeSample)
open ComplexPhase (logSample)
open ComplexQuarticVariation (weight weight_bound weightedPhase)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiberRightInverse (multiply_negative_right)
open GaussianRationalHorner (canonical positive_product qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product qone)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GeneratedExponentTables (count)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightRealLogStep (logStep)
open PrimeRemainderRealWeightStep (weight_step weightFloor)
open RawCharacterFractionalLogWeight (first_term term)
open RawCharacterRightStripTail (phase_bound power_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cancel_step (D y : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hy : Γ ⊢[PRAAx] canonical y) :
    Γ ⊢[PRAAx] qmul (radiusPoint D one) (qmul (qnegative (radiusPoint one D)) y) ≐ qnegative y := by
  let X := radiusPoint D one
  let Y := radiusPoint one D
  have h : Γ ⊢[PRAAx] qmul X (qnegative Y) ≐ qnegative qone :=
    (multiply_negative_right X Y).eqTrans (negative_congr (inverse_radius one D (le_refl _) hD))
  exact ((qmul_associative X (qnegative Y) y).eqSymm.eqTrans (qmul_congr h (.eqRefl _))).eqTrans
    ((negative_product qone y).eqSymm.eqTrans
      (negative_congr ((qmul_commutative qone y).eqTrans (qmul_one_right y hy))))

/-- The finite-difference estimate scales by any fixed row amplitude.
The base weight keeps its arbitrary upper budget 1/P. -/
theorem fixed_amplitude_step (Z M K p N a b D B P : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hK : Γ ⊢[PRAAx] le (weightFloor p b D) K)
    (hP : Γ ⊢[PRAAx] le one P) (hw : Γ ⊢[PRAAx] bounded (weight K a b N) one P)
    (hZ : Γ ⊢[PRAAx] bounded Z M one) :
    let U := unit p
    let W := qmul Z (weight K a b N)
    let V := qmul Z (weight K (a*D+b) (b*D) N)
    Γ ⊢[PRAAx] distanceBounded (adjacentQuotient W V D) (qnegative (qmul W (logSample p N)))
      (M*(num 17*(P*(D*D))+(B*B)*U+num 14*(D*D))) (P*D*U) := by
  intro U W V
  let A := weight K a b N
  let F := weight K (a*D+b) (b*D) N
  let L := logSample p N
  let X := qnegative (radiusPoint one D)
  let H := P*(D*D*U)
  let C := num 17*(P*(D*D))+(B*B)*U+num 14*(D*D)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hH : Γ ⊢[PRAAx] le one H :=
    positive_product _ _ hP (positive_product _ _ (positive_product _ _ hD hD) hU)
  have err := weight_step K p N a b D B P hN hb hD hB hBD hK hP hw
  have step := distance_radius_mono _ _ _ _ C H (positive_product _ _ hU hH) hH
    (le_of_eq_add (d := zero) (by dsimp only [C,H,U]; ipra_ring)) err
  have scale := distance_mul_left_one hH hZ step
  have unscaled : Γ ⊢[PRAAx] qmul Z (qmul A (logStep p N D)) ≐ qmul X (qmul W L) := by
    exact ((qmul_associative Z A (qmul X L)).eqSymm.eqTrans
      ((qmul_associative W X L).eqSymm.eqTrans (qmul_congr (qmul_commutative W X) (.eqRefl L)))).eqTrans
        (qmul_associative X W L)
  have rows := distance_congr (multiplication_difference Z F A).eqSymm unscaled (.eqRefl _) (.eqRefl _) scale
  have multiplied := distance_mul_left_one hH (radius_bounded D one (le_refl _)) rows
  have signed := distance_congr (.eqRefl _) (cancel_step D (qmul W L) hD (qmul_canonical _ _))
    (.eqRefl _) (.eqRefl _) multiplied
  have den := positive_product (P*D) U (positive_product _ _ hP hD) hU
  exact distance_radius_mono _ _ _ H (M*C) (P*D*U) hH den
    (le_of_eq_add (d := zero) (by dsimp only [H,U]; ipra_ring)) signed

/-- The generic increment applies directly to the original retained
character rows, keeping the common character and phase clocks. -/
theorem retained_row_step (q o c K p N a b u v den D B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hK : Γ ⊢[PRAAx] le (weightFloor p b D) K) :
    let U := unit p
    let W := primeSample q o c K p N a b u v den
    let V := primeSample q o c K p N (a*D+b) (b*D) u v den
    Γ ⊢[PRAAx] distanceBounded (adjacentQuotient W V D) (qnegative (term q o c K p p N a b u v den one))
      (two*(num 17*(N*(D*D))+(B*B)*U+num 14*(D*D))) (N*D*U) := by
  intro U W V
  let t := sample q o c N
  let s := ComplexPhase.sample p N u v den
  let Z := qmul t s
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have cb := LocalEulerScheduledUnit.sample_unit_reserve q o c N (Common.pos_of_one_le hq) ho hc
  have actual := bounded_product _ _ _ _ _ _ h64 h64 cb (phase_bound p N u v den hN hden hp)
  have hZ : Γ ⊢[PRAAx] bounded Z two one :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ h64 h64) (le_refl _)
      (le_of_eq_add (d := num 3967) (by ipra_ring)) actual
  have decay := power_weight one K a b N hb (le_congr (one_mul b).eqSymm (.eqRefl _) ha) hN
  have hW : Γ ⊢[PRAAx] bounded (weight K a b N) one N :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) hN
      (le_congr ((congrMul (pw_one N) (.eqRefl _)).eqTrans (mul_comm _ _)) (one_mul _).eqSymm decay)
      (weight_bound K a b N)
  have row (r t' : PTm n) : Γ ⊢[PRAAx] primeSample q o c K p N r t' u v den ≐ qmul Z (weight K r t' N) :=
    (qmul_congr (.eqRefl _) (qmul_commutative (weight K r t' N) s)).eqTrans
      (qmul_associative t s (weight K r t' N)).eqSymm
  have base : Γ ⊢[PRAAx] term q o c K p p N a b u v den one ≐ qmul (qmul Z (weight K a b N)) (logSample p N) :=
    (first_term q o c K p p N a b u v den).eqTrans (qmul_congr (row a b) (.eqRefl _))
  exact distance_congr (qmul_congr (.eqRefl _) (qsub_congr (row (a*D+b) (b*D)).eqSymm (row a b).eqSymm))
    (negative_congr base.eqSymm) (.eqRefl _) (.eqRefl _)
    (fixed_amplitude_step Z two K p N a b D B N hN hb hD hB hBD hK hN hW hZ)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealDirichletStep
