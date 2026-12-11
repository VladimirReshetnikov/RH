import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLogEulerRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterInvolutionPhase
import IPRADerivations.Core.RewriteTactics

/-! The real signs at the ordinary twist class replace all sampled
outer factors in the finite logarithmic Euler sum, at a paid clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionExactSignSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_triangle_same)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (qone bound_congr bounded_product_one)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open CharacterHalfTurnReadback (halfTurnClock)
open GeneratedExponentTables (count subst_count)
open GeneratedRealCharacterSample (signedPoint subst_signedPoint)
open RawExponentTableProgram (totientT)
open RetainedCharacterColumnReindex
  (augmentedSample subst_augmentedSample augmented_sample_retained augmented_sample_principal)
open RetainedCharacterInvolutionColumn (ordinary_twist_class)
open RetainedCharacterInvolutionPhase (ordinary_sample_near_sign)
open RetainedInvolutionWeightedSum (parameters subst_parameters eulerBody euler_body_at signed_euler_body_at)
open OrdinaryInvolutionLogEulerRows
  (modulus residue weightBody weightData subst_weightData cutoffCap subst_cutoffCap cutoff_caps
    phaseClock classLogSum signedLogSumAt paid_log_sum_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sign (o : PTm n) : PTm n :=
  sel (eqb o (count modulus)) qone (signedPoint modulus o residue)

ipra_subst sign [sel, modulus, residue, subst_signedPoint]

private theorem modulus_positive : Γ ⊢[PRAAx] (modulus : PTm n) ≐ succ (pred modulus) :=
  Common.pos_of_one_le (by unfold modulus; ipra_le!)

private theorem augmented_congr (c N : PTm n) {o j : PTm n} (h : Γ ⊢[PRAAx] o ≐ j) :
    Γ ⊢[PRAAx] augmentedSample modulus c N o ≐ augmentedSample modulus c N j := by
  ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl (modulus : PTm n), .eqRefl c, .eqRefl N, h] using [subst_augmentedSample]

private theorem signed_at_later_clock (o c t : PTm n) (ho : Γ ⊢[PRAAx] lt o (succ (count modulus)))
    (hc : Γ ⊢[PRAAx] le (halfTurnClock (totientT modulus) t) c) :
    Γ ⊢[PRAAx] distanceBounded (augmentedSample modulus c residue o) (sign o) one (unit t) := by
  ipra_rcases (Order.lt_succ_cases ho) as retained | principal with [hc]
  · have exactSign : _ ⊢[PRAAx] sign o ≐ signedPoint modulus o residue := sel_zero (eqb_zero_of_lt retained)
    exact distance_congr (augmented_sample_retained _ _ _ _ retained).eqSymm exactSign.eqSymm
      (.eqRefl _) (.eqRefl _) (ordinary_sample_near_sign o c t retained hc).andE₂
  · have read := (augmented_congr c residue principal).eqTrans (augmented_sample_principal modulus c residue)
    have unitA : (o ≐ count modulus) :: Γ ⊢[PRAAx] gcd residue modulus ≐ one :=
      (ordinary_twist_class (Γ := (o ≐ count modulus) :: Γ)).andE₁
    have sampleOne : (o ≐ count modulus) :: Γ ⊢[PRAAx]
        augmentedSample modulus c residue o ≐ qone := by
      have eq : (o ≐ count modulus) :: Γ ⊢[PRAAx]
          naturalPoint (eqb (gcd residue modulus) one) ≐ naturalPoint one := by
        ipra_congr (naturalPoint (var 0) : PTm 1) with [eqb_of_eq unitA] using [subst_naturalPoint]
      exact read.eqTrans eq
    have exactOne : (o ≐ count modulus) :: Γ ⊢[PRAAx] sign o ≐ qone :=
      sel_one (eqb_of_eq principal)
    exact distance_congr sampleOne.eqSymm exactOne.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive t) (zero_le one) (distance_refl_zero qone (unit t) (unit_positive t)))

private theorem augmented_unit_bound (c N o : PTm n) (ho : Γ ⊢[PRAAx] lt o (succ (count modulus)))
    (hc : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) c) :
    Γ ⊢[PRAAx] bounded (augmentedSample modulus c N o) two one := by
  ipra_rcases (Order.lt_succ_cases ho) as retained | principal with [hc]
  · have raw := RetainedCharacterDyadicRadius.sample_bound modulus o c N zero modulus_positive retained hc
    have h0 := pw_zero (Γ := lt o (count modulus) :: Γ) two
    exact bound_congr (augmented_sample_retained _ _ _ _ retained).eqSymm
      ((congrAdd h0 (.eqRefl _)).eqTrans (by ipra_ring)) h0 raw
  · have read := (augmented_congr c N principal).eqTrans (augmented_sample_principal modulus c N)
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (le_trans (Common.eqb_le_one _ _) Common.one_le_two)
        (CharacterPiRadius.natural_point_bounded _))

private def cutoff (X K p c o : PTm n) : PTm n :=
  sum (eulerBody weightBody) X (pairT o (parameters modulus residue c (weightData K p)))

private def cutoffRadius (X K : PTm n) : PTm n := X*(two*cutoffCap X K)

ipra_subst cutoffRadius

private theorem cutoff_bounded (X K p c o : PTm n) (ho : Γ ⊢[PRAAx] lt o (succ (count modulus)))
    (hc : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) c) :
    Γ ⊢[PRAAx] bounded (cutoff X K p c o) (cutoffRadius X K) one := by
  unfold cutoff cutoffRadius
  ipra_qsum_bound (two*cutoffCap X K) one [hi] with [ho, hc]
    using [subst_parameters, subst_weightData, subst_cutoffCap, modulus, residue, subst_count,
      RetainedCharacterDyadicRadius.phaseClock, CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift X) :: Γ.map Fm.shift
  have wCap : Δ ⊢[PRAAx] bounded (inst2 weightBody i (weightData (Syn.shift K) (Syn.shift p)))
      (cutoffCap (Syn.shift X) (Syn.shift K)) one := by
    have cap := (cutoff_caps (Γ := Γ) X K p).allOpen.wk.impE hi
    simpa only [subst_weightData, subst_cutoffCap, Syn.shift, Δ, i] using cap
  let c' := Syn.shift c
  let o' := Syn.shift o
  let x' := weightData (Syn.shift K) (Syn.shift p)
  have ho' : Δ ⊢[PRAAx] lt o' (succ (count (modulus : PTm (n+1)))) := by
    simpa only [Δ, i, o', Syn.shift, subst_count, modulus, PTm.subst_num, PTm.subst_succ] using ho
  have hc' : Δ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) c' := by
    simpa only [Δ, i, c', Syn.shift, RetainedCharacterDyadicRadius.phaseClock,
      CharacterRootPhaseCutoffs.subst_phasePrecisionFloor, PTm.subst_add, PTm.subst_num, PTm.subst_zero] using hc
  have phase : Δ ⊢[PRAAx] bounded (augmentedSample modulus c' (succ i) o') two one :=
    augmented_unit_bound (Γ := Δ) c' (succ i) o' ho' hc'
  have row := euler_body_at (Γ := Δ) weightBody modulus residue c' x' i o'
  have result := bound_congr row.eqSymm (.eqRefl _) (.eqRefl _) (bounded_product_one phase wCap)
  simpa only [Δ, i, c', o', x', Syn.shift, subst_pairT, subst_parameters, subst_weightData, modulus,
    residue, PTm.subst_num, PTm.subst_mul, subst_cutoffCap] using result

/-- The same inner cutoff is multiplied by the exact discrete sign. -/
def exactSignBody : PTm 2 :=
  qmul (sign (var 0)) (sum (eulerBody weightBody) (fstT (var 1)) (pairT (var 0) (sndT (var 1))))

private theorem exact_sign_body_at (X K p c o : PTm n) :
    Γ ⊢[PRAAx] inst2 exactSignBody o (pairT X (parameters modulus residue c (weightData K p))) ≐
      qmul (sign o) (cutoff X K p c o) := by
  simp only [exactSignBody, inst2, subst_qmul, subst_sign, subst_sum, subst_pairT,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
    (GaussianRationalFiniteSum.sum_index_congr _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _)))

def exactSignSumAt (X K p c : PTm n) : PTm n :=
  sum exactSignBody (succ (count modulus)) (pairT X (parameters modulus residue c (weightData K p)))

private def signCost (X K : PTm n) : PTm n := succ (count modulus)*cutoffRadius X K

private theorem signed_to_exact (X K p c t : PTm n)
    (hc : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) c)
    (ht : Γ ⊢[PRAAx] le (halfTurnClock (totientT modulus) t) c) :
    Γ ⊢[PRAAx] distanceBounded (signedLogSumAt X K p c) (exactSignSumAt X K p c) (signCost X K) (unit t) := by
  let N : PTm n := succ (count modulus)
  let x := pairT X (parameters modulus residue c (weightData K p))
  have rows : Γ ⊢[PRAAx] termsDistance (RetainedInvolutionWeightedSum.signedEulerBody weightBody)
      exactSignBody N x x (cutoffRadius X K) (unit t) := by
    unfold termsDistance
    ipra_enter [hi] with [hc, ht] using [N, x, modulus, residue, subst_count, subst_parameters, subst_weightData,
      subst_cutoffRadius, RetainedCharacterDyadicRadius.phaseClock, CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,
      halfTurnClock, RawExponentTableProgram.subst_totientT, GaussianRootSchedule.subst_binaryLength,
      CharacterRootQuarterSeparation.halfTurnDenominator, CharacterRootQuarterSeparation.halfTurnPrecision,
      CharacterRootQuarterFactors.separationFactor, CharacterRootQuarterProduct.fourthPowerBudget,
      CharacterCyclicRootMultiplication.cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
      CharacterRootPhaseCutoffs.productBudget]
    let i : PTm (n+1) := var 0
    let Δ := lt i (succ (count (modulus : PTm (n+1)))) :: Γ.map Fm.shift
    let T := cutoff (Syn.shift X) (Syn.shift K) (Syn.shift p) (Syn.shift c) i
    let A := augmentedSample modulus (Syn.shift c) residue i
    let S := sign i
    have left := (signed_euler_body_at (Γ := Δ) weightBody modulus residue (Syn.shift c) (Syn.shift X)
      (weightData (Syn.shift K) (Syn.shift p)) i).eqTrans (qmul_commutative A T)
    have right := (exact_sign_body_at (Γ := Δ) (Syn.shift X) (Syn.shift K) (Syn.shift p) (Syn.shift c) i).eqTrans
      (qmul_commutative S T)
    have near := signed_at_later_clock i (Syn.shift c) (Syn.shift t) hi ht
    have cap := cutoff_bounded (Syn.shift X) (Syn.shift K) (Syn.shift p) (Syn.shift c) i hi hc
    exact distance_congr left.eqSymm right.eqSymm (Common.mul_one_right _) (.eqRefl _)
      (distance_mul_left_one (unit_positive _) cap near)
  exact sum_distance _ _ N x x _ _ (unit_positive t) rows

private def signPrecision (X K s : PTm n) : PTm n := succ s+binaryLength (signCost X K)

def exactSignClock (X K s : PTm n) : PTm n :=
  phaseClock X K (succ s)+RetainedCharacterDyadicRadius.phaseClock zero+
    halfTurnClock (totientT modulus) (signPrecision X K s)

def exactSignSum (X K p s : PTm n) : PTm n := exactSignSumAt X K p (exactSignClock X K s)

/-- Both the orthogonality error and the replacement of the sampled
involution values by exact signs are paid in the same finite sum. -/
theorem paid_exact_sign_sum (X K p s : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (exactSignSum X K p s) (classLogSum X K p) one (unit s) := by
  let c := exactSignClock X K s
  let t := signPrecision X K s
  let E := signCost X K
  let D := unit (succ s)
  have hc : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) c := by
    dsimp only [c, exactSignClock]
    ipra_le!
  have ht : Γ ⊢[PRAAx] le (halfTurnClock (totientT modulus) t) c := by
    dsimp only [c, exactSignClock, t]
    ipra_le!
  have hp : Γ ⊢[PRAAx] le (phaseClock X K (succ s)) c := by
    dsimp only [c, exactSignClock]
    ipra_le!
  have pay : Γ ⊢[PRAAx] le (E*D) (one*unit t) := by
    have budget := (binary_length_correct (Γ := Γ) E).andE₁
    exact le_congr (.eqRefl _) ((mul_comm _ _).eqTrans
      ((pw_add two (succ s) (binaryLength E)).eqSymm.eqTrans (one_mul _).eqSymm))
      (mul_le_mul_right D budget)
  have signError := distance_radius_mono _ _ _ _ one D (unit_positive t) (unit_positive (succ s))
    pay (signed_to_exact X K p c t hc ht)
  have reverse := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (unit_positive (succ s)) signError
  have together := distance_triangle_same _ _ _ _ _ _ (unit_positive (succ s)) reverse (paid_log_sum_at X K p (succ s) c hp)
  have hscale : Γ ⊢[PRAAx] (one+one)*unit s ≐ one*D :=
    (show Γ ⊢[PRAAx] (one+one)*unit s ≐ unit s*two by ipra_ring).eqTrans
      ((pw_succ two s).eqSymm.eqTrans (one_mul _).eqSymm)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (succ s)) (unit_positive s)
    (le_congr (.eqRefl _) hscale (le_refl _)) together

#print axioms paid_exact_sign_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionExactSignSum
