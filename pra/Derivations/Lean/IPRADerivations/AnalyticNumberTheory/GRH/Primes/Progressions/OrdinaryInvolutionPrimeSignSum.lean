import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerPrimeProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionExactSignSum

/-! Character orthogonality for the literal first-power Euler weights,
with exact signs at the ordinary twist residue. -/

set_option autoImplicit false
set_option maxRecDepth 1024

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionPrimeSignSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GeneratedExponentTables (count subst_count)
open RawExponentTableProgram (totientT)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedCharacterColumnReindex (augmentedSample)
open RetainedCharacterInvolutionColumn (ordinary_twist_class)
open RetainedInvolutionWeightedSum
  (parameters subst_parameters eulerBody euler_body_at signedEulerBody signed_euler_body_at
    classSum character_first_eq class_sum_through_characters)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionExactSignSum (sign subst_sign signed_at_later_clock augmented_unit_bound)
open OrdinaryEulerPrimeProjection (primeWeightBody primeWeightData subst_primeWeightData prime_weight_at prime_weight_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primeCutoff (M L a b c o : PTm n) : PTm n :=
  sum (eulerBody primeWeightBody) M (pairT o (parameters modulus residue c (primeWeightData L a b)))

ipra_subst primeCutoff [modulus, residue, subst_parameters, subst_primeWeightData]

def exactPrimeBody : PTm 2 :=
  qmul (sign (var 0)) (sum (eulerBody primeWeightBody) (fstT (var 1)) (pairT (var 0) (sndT (var 1))))

def exactPrimeSum (M L a b c : PTm n) : PTm n :=
  sum exactPrimeBody (succ (count modulus)) (pairT M (parameters modulus residue c (primeWeightData L a b)))

def classPrimeSum (M L a b : PTm n) : PTm n :=
  classSum primeWeightBody modulus residue M (primeWeightData L a b)

ipra_subst exactPrimeSum [modulus, residue, subst_count, subst_parameters, subst_primeWeightData]

theorem exact_prime_at (M L a b c o : PTm n) :
    Γ ⊢[PRAAx] inst2 exactPrimeBody o (pairT M (parameters modulus residue c (primeWeightData L a b))) ≐
      qmul (sign o) (primeCutoff M L a b c o) := by
  simp only [exactPrimeBody, inst2, subst_qmul, subst_sign, subst_sum, subst_pairT,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
    (GaussianRationalFiniteSum.sum_index_congr _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _)))

private theorem weight_caps (M L a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      bounded (inst2 primeWeightBody (var 0) (Syn.shift (primeWeightData L a b))) one one) := by
  ipra_enter [_hi] with [hb, ha] using [subst_primeWeightData]
  exact bound_congr (prime_weight_at _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (prime_weight_cap _ _ _ _ (Common.one_le_succ _) hb ha)

private theorem cutoff_bound (M L a b c o : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (ho : Γ ⊢[PRAAx] lt o (succ (count modulus)))
    (hc : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) c) :
    Γ ⊢[PRAAx] bounded (primeCutoff M L a b c o) (M*two) one := by
  unfold primeCutoff
  ipra_qsum_bound two one [hi] with [hb, ha, ho, hc]
    using [subst_parameters, subst_primeWeightData, modulus, residue, subst_count,
      RetainedCharacterDyadicRadius.phaseClock, subst_phasePrecisionFloor]
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift M) :: Γ.map Fm.shift
  have ho' : Δ ⊢[PRAAx] lt (Syn.shift o) (succ (count (modulus : PTm (n+1)))) := by
    simpa only [Δ, i, Syn.shift, subst_count, modulus, PTm.subst_num, PTm.subst_succ] using ho
  have hc' : Δ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) (Syn.shift c) := by
    simpa only [Δ, i, Syn.shift, RetainedCharacterDyadicRadius.phaseClock,
      subst_phasePrecisionFloor, PTm.subst_add, PTm.subst_num, PTm.subst_zero] using hc
  have phase : Δ ⊢[PRAAx] bounded (augmentedSample modulus (Syn.shift c) (succ i) (Syn.shift o)) two one :=
    augmented_unit_bound (Γ := Δ) (Syn.shift c) (succ i) (Syn.shift o) ho' hc'
  have cap' : Δ ⊢[PRAAx] bounded (inst2 primeWeightBody i
      (primeWeightData (Syn.shift L) (Syn.shift a) (Syn.shift b))) one one := by
    exact bound_congr (prime_weight_at _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
      (prime_weight_cap _ _ _ _ (Common.one_le_succ _) hb ha)
  have row := euler_body_at (Γ := Δ) primeWeightBody modulus residue (Syn.shift c)
    (primeWeightData (Syn.shift L) (Syn.shift a) (Syn.shift b)) i (Syn.shift o)
  have result := bound_congr row.eqSymm (Common.mul_one_right two) (.eqRefl one) (bounded_product_one phase cap')
  simpa only [Δ, i, Syn.shift, subst_pairT, subst_parameters, subst_primeWeightData, modulus, residue,
    PTm.subst_num, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero] using result

private theorem sampled_sign_error (M L a b c t : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hc : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) c)
    (ht : Γ ⊢[PRAAx] le (halfTurnClock (totientT modulus) t) c) :
    let N := succ (count modulus)
    let x := pairT M (parameters modulus residue c (primeWeightData L a b))
    Γ ⊢[PRAAx] distanceBounded (sum (signedEulerBody primeWeightBody) N x) (exactPrimeSum M L a b c)
      (N*(M*two)) (unit t) := by
  intro N x
  refine sum_distance _ _ N x x _ _ (unit_positive t) ?_
  unfold termsDistance
  ipra_enter [ho] with [hb, ha, hc, ht] using [N, x, modulus, residue, subst_count, subst_parameters, subst_primeWeightData,
    RetainedCharacterDyadicRadius.phaseClock, subst_phasePrecisionFloor, halfTurnClock,
    RawExponentTableProgram.subst_totientT, GaussianRootSchedule.subst_binaryLength,
    CharacterRootQuarterSeparation.halfTurnDenominator, CharacterRootQuarterSeparation.halfTurnPrecision,
    CharacterRootQuarterFactors.separationFactor, CharacterRootQuarterProduct.fourthPowerBudget,
    CharacterCyclicRootMultiplication.cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
    CharacterRootPhaseCutoffs.productBudget]
  let o : PTm (n+1) := var 0
  let Δ := lt o (succ (count (modulus : PTm (n+1)))) :: Γ.map Fm.shift
  let T := primeCutoff (Syn.shift M) (Syn.shift L) (Syn.shift a) (Syn.shift b) (Syn.shift c) o
  let A := augmentedSample modulus (Syn.shift c) residue o
  let S := sign o
  have left := (signed_euler_body_at (Γ := Δ) primeWeightBody modulus residue (Syn.shift c) (Syn.shift M)
    (primeWeightData (Syn.shift L) (Syn.shift a) (Syn.shift b)) o).eqTrans (qmul_commutative A T)
  have right := (exact_prime_at (Γ := Δ) (Syn.shift M) (Syn.shift L) (Syn.shift a) (Syn.shift b) (Syn.shift c) o).eqTrans
    (qmul_commutative S T)
  have near := signed_at_later_clock o (Syn.shift c) (Syn.shift t) ho ht
  have cap := cutoff_bound (Syn.shift M) (Syn.shift L) (Syn.shift a) (Syn.shift b) (Syn.shift c) o hb ha ho hc
  exact distance_congr left.eqSymm right.eqSymm (Common.mul_one_right _) (.eqRefl _)
    (distance_mul_left_one (unit_positive _) cap near)

/-- The class prime mass is recovered from all exact signed character
cutoffs with an explicit error at any sufficiently late phase clock. -/
theorem exact_prime_class (M L a b c t : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hc : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) c)
    (ht : Γ ⊢[PRAAx] le (halfTurnClock (totientT modulus) t) c)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision modulus t)) c) :
    let N := succ (count modulus)
    let E := N*CharacterCyclicRootMultiplication.cyclicProductBudget+one
    Γ ⊢[PRAAx] distanceBounded (exactPrimeSum M L a b c) (classPrimeSum M L a b)
      (N*(M*two)+M*(one*E)) (unit t) := by
  intro N E
  have signError := sampled_sign_error M L a b c t hb ha hc ht
  have reverse := distance_symmetric _ _ _ _ (unit_positive t) signError
  ipra_rcases (ordinary_twist_class (Γ := Γ)) as ⟨coprime, square⟩
  have hq : Γ ⊢[PRAAx] le two (modulus : PTm n) := by unfold modulus; ipra_le!
  have hr : Γ ⊢[PRAAx] le one (residue : PTm n) := by unfold residue; ipra_le!
  have hu : Γ ⊢[PRAAx] lt (residue : PTm n) modulus := by unfold residue modulus; ipra_le!
  have col := class_sum_through_characters primeWeightBody modulus residue c M
    (primeWeightData L a b) t one hq hr hu coprime square hp
    (by simpa only [Syn.shift, PTm.subst_succ, PTm.subst_zero] using weight_caps M L a b hb ha)
  have row := distance_congr (character_first_eq primeWeightBody modulus residue c M (primeWeightData L a b))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) col
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive t) reverse row

#print axioms exact_prime_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionPrimeSignSum
