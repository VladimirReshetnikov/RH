import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaComputedMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaNormalizedRateLimit

/-! A common finite run now pays both the forward-difference error
and the replacement of its multiplier by the named logarithmic slope.
The signed integer moment and the chart coefficient remain at the
original grid input. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaCofinalMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale (natScale natScale_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (budget)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bounded_difference_one power powerF qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderHarmonicEntryReadback (mesh)
open RationalHarmonicInterval (horizon)
open SignedGammaComputedMesh (harmonicClock meshPairAt mesh_pair_at_input namedNodes precision)
open SignedGammaComputedMoment (denominator denominator_bounds moment_at_precision_at)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaLiteralBaseRows (meshRate physicalBody)
open SignedGammaMomentBudget (componentMoment)
open SignedGammaNormalizedRateLimit
  (dividedRate negativeLogSample rate_power_against_log requiredDenominator slopeClock)
open SignedGammaPhysicalJetRows (chartRows)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integerMoment (grid : Grid) (H : PTm 1) (f : PTm 2) (x : PTm n) : PTm n :=
  componentMoment (geometricGrid grid H) f (scalarAt H x) x

def signedInteger (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x : PTm n) : PTm n :=
  qsub (radiusPoint (integerMoment grid H fpos x) one) (radiusPoint (integerMoment grid H fneg x) one)

def ratePrecision (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x r : PTm n) : PTm n :=
  let M := pw (scalarAt grid.scale x) (num 3)
  let K := scalarAt grid.order x
  let C := integerMoment grid H fpos x+integerMoment grid H fneg x
  binaryLength ((C*budget (one+M) one K)*unit (succ r))

def fineDenominator (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x E floor r : PTm n) : PTm n :=
  let a := scalarAt grid.scale x
  let t := ratePrecision grid H fpos fneg x r
  denominator grid H fpos fneg x E (floor+requiredDenominator a t) (succ r)

def harmonicIndex (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q r : PTm n) : PTm n :=
  harmonicClock grid H fpos fneg x Q+slopeClock (scalarAt grid.scale x) (ratePrecision grid H fpos fneg x r)

private theorem integer_moment_congr (grid : Grid) (H : PTm 1) (f : PTm 2) {x y : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] integerMoment grid H f x ≐ integerMoment grid H f y := by
  have order : Γ ⊢[PRAAx] scalarAt H x ≐ scalarAt H y := Prf.eqCongr H (fun _ => hx)
  unfold integerMoment
  ipra_congr (componentMoment (geometricGrid grid H) f (var 0) (var 1) : PTm 2)
    with [order, hx] using [componentMoment]

/-- With the original named physical scalar rows paid on the computed
mesh, the leading coefficient times the factorial agrees with the
signed integer moment scaled by the independently observed logarithmic
power. Both the fine mesh and the logarithm can be observed later than
independently specified floors. -/
theorem named_moment_at_precision (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2)
    (x C E fineFloor logFloor r : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt grid.order x)) :
    let Q := fineDenominator grid H fpos fneg x E fineFloor r
    let l := harmonicIndex grid H fpos fneg x Q r
    let p := meshPairAt grid H fpos fneg x Q l
    let y := namedNodes grid H fpos fneg x Q
    let a := scalarAt grid.scale x
    let S := scalarAt grid.denominator x
    let K := scalarAt grid.order x
    let b := slopeClock a (ratePrecision grid H fpos fneg x r)+logFloor
    (Γ ⊢[PRAAx] chartRows grid H fpos fneg physicalBody p y C Q E) →
    (Γ ⊢[PRAAx] distanceBounded
      (qmul (power (negativeLogSample S a b) K) (signedInteger grid H fpos fneg x))
      (natScale (fact K) (entry C zero)) one (unit r)) := by
  intro Q l p y a S K b chart
  let t := ratePrecision grid H fpos fneg x r
  let P := integerMoment grid H fpos x
  let M := integerMoment grid H fneg x
  let I := signedInteger grid H fpos fneg x
  let N := succ K
  let J := precision grid H fpos fneg x Q
  let L := horizon (succ S) S (mesh l)
  let u := meshRate S a Q N l L J
  let U := power (dividedRate S a Q N l L J) K
  let V := power (negativeLogSample S a b) K
  let F := fineFloor+requiredDenominator a t
  let B := unit (succ r)
  let G := budget (one+pw a (num 3)) one K
  have paid := denominator_bounds (Γ := Γ) grid H fpos fneg x E F (succ r)
  have hQ : Γ ⊢[PRAAx] le one Q := paid.andE₁
  have hFine : Γ ⊢[PRAAx] le (requiredDenominator a t) Q :=
    le_trans (le_add_left _ _) paid.andE₂.andE₂.andE₁
  have lClock : Γ ⊢[PRAAx] le (harmonicClock grid H fpos fneg x Q) l := le_add_right _ _
  have lSlope : Γ ⊢[PRAAx] le (slopeClock a t) l := le_add_left _ _
  have bSlope : Γ ⊢[PRAAx] le (slopeClock a t) b := le_add_right _ _
  have hB : Γ ⊢[PRAAx] le one B := unit_positive _
  have hT : Γ ⊢[PRAAx] le one (unit t) := unit_positive _
  have rate := rate_power_against_log S a Q N l L J b t K hS ha hQ (le_refl _) hFine lSlope bSlope
  have iBound : Γ ⊢[PRAAx] bounded I (P+M) one :=
    bounded_difference_one (radius_bounded P one (le_refl one)) (radius_bounded M one (le_refl one))
  have powerChange := distance_mul_left_one hT iBound rate
  have price : Γ ⊢[PRAAx] le (((P+M)*G)*B) (one*unit t) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (binary_length_correct (((P+M)*G)*B)).andE₁
  have renamed : Γ ⊢[PRAAx] distanceBounded (qmul U I) (qmul V I) one B :=
    distance_radius_mono _ _ _ _ _ _ hT hB price
      (distance_congr (qmul_commutative I U) (qmul_commutative I V) (.eqRefl _) (.eqRefl _) powerChange)
  have orig := moment_at_precision_at grid H fpos fneg x C E F (succ r) l hS ha hC lClock chart
  have inputEq : Γ ⊢[PRAAx] fstT p ≐ x := mesh_pair_at_input grid H fpos fneg x Q l
  have kEq : Γ ⊢[PRAAx] scalarAt grid.order (fstT p) ≐ K := Prf.eqCongr grid.order (fun _ => inputEq)
  have signedEq : Γ ⊢[PRAAx] signedInteger grid H fpos fneg (fstT p) ≐ I :=
    qsub_congr (radius_congr (integer_moment_congr grid H fpos inputEq) (.eqRefl one))
      (radius_congr (integer_moment_congr grid H fneg inputEq) (.eqRefl one))
  have rateEq : Γ ⊢[PRAAx] quotient (qsub (sndT p) qone) (radiusPoint one Q) ≐ dividedRate S a Q N l L J := by
    change Γ ⊢[PRAAx] quotient (qsub (sndT (pairT x u)) qone) (radiusPoint one Q) ≐
      quotient (qsub u qone) (radiusPoint one Q)
    ipra_congr (quotient (qsub (var 0) qone) (var 1) : PTm 2) with [snd_pair x u, .eqRefl _]
      using [quotient]
  have coeff : Γ ⊢[PRAAx] fact (scalarAt grid.order (fstT p)) ≐ fact K := by
    ipra_congr (fact (var 0) : PTm 1) with [kEq] using [fact]
  have near : Γ ⊢[PRAAx] distanceBounded (qmul U I) (natScale (fact K) (entry C zero)) one B :=
    distance_congr (qmul_congr (congrAp2 powerF kEq rateEq) signedEq)
      (natScale_congr coeff (.eqRefl _)) (.eqRefl _) (.eqRefl _) orig
  have both := distance_triangle_same _ _ _ _ _ B hB
    (distance_symmetric _ _ _ B hB renamed) near
  have totalPay : Γ ⊢[PRAAx] (one+one)*unit r ≐ one*B :=
    (by ipra_ring : Γ ⊢[PRAAx] (one+one)*unit r ≐ two*unit r).eqTrans
      ((AggregateChain.unit_succ r).eqSymm.eqTrans (one_mul B).eqSymm)
  exact distance_radius_mono _ _ _ _ _ _ hB (unit_positive r)
    (le_congr (.eqRefl _) totalPay (le_refl _)) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaCofinalMoment
