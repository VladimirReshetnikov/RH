import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerPositiveScalingConstant
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPrimePowerCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedInvolutionWeightedSum
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.SumLemmas

/-! The real-axis logarithmic Euler weights use the original inverse
power at `σ = 1 + 2^-K`, divided by the exact exponent of the prime
power. The weighted character transpose for the ordinary twist class
pays its finite phase observation error at a computed clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionLogEulerRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrVal)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (val_pw)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds
  (unit subst_unit unit_positive bounded_radius_mono_one bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded subst_radiusPoint)
open GaussianEulerPositiveScalingConstant
  (inverseF inverseData subst_inverseData inverseBound subst_inverseBound inverse_sample_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedCharacterInvolutionColumn (ordinary_twist_class)
open RetainedInvolutionWeightedSum
  (parameters matrix signedEulerBody classSum character_first_eq class_sum_through_characters)
open RetainedPrimePowerCoefficients
  (indicator exponent subst_indicator subst_exponent indicator_support indicator_at_power base_at_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponentNumerator (K : PTm n) : PTm n := radiusNumerator (succ (unit K))

ipra_subst exponentNumerator

def inversePower (K p N : PTm n) : PTm n :=
  ap2 inverseF p (inverseData (exponentNumerator K) (unit K) N one)

ipra_subst inversePower [subst_inverseData, subst_ap2]

/-- The logarithmic Euler summand at a positive integer, with the
original prime-power support test. -/
def weight (K p N : PTm n) : PTm n :=
  sel (indicator N) (qmul (radiusPoint one (exponent N)) (inversePower K p N)) qzero

ipra_subst weight [sel, subst_indicator, subst_exponent, subst_radiusPoint]

def weightBody : PTm 2 := weight (fstT (var 1)) (sndT (var 1)) (succ (var 0))

def weightData (K p : PTm n) : PTm n := pairT K p

ipra_subst weightData

theorem weight_at (K p i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (weightData K p) ≐ weight K p (succ i) := by
  simp only [weightBody, weightData, inst2, subst_weight, subst_fstT, subst_sndT,
    PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (weight (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair K p, snd_pair K p, .eqRefl _] using [subst_weight]

theorem weight_off_prime_powers (K p N : PTm n) (h : Γ ⊢[PRAAx] indicator N ≐ zero) :
    Γ ⊢[PRAAx] weight K p N ≐ qzero :=
  sel_zero h

theorem weight_at_prime_power (K p q j : PTm n) (hq : Γ ⊢[PRAAx] Primes.prime q)
    (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] weight K p (pw q j) ≐ qmul (radiusPoint one j) (inversePower K p (pw q j)) := by
  let N := pw q j
  have exp : Γ ⊢[PRAAx] exponent N ≐ j :=
    (congrVal (base_at_power q j hq hj) (.eqRefl N)).eqTrans (val_pw j hq.andE₁)
  have radius : Γ ⊢[PRAAx] radiusPoint one (exponent N) ≐ radiusPoint one j :=
    GaussianDominantPairAlgebra.radius_congr (.eqRefl _) exp
  exact (sel_one (indicator_at_power q j hq hj)).eqTrans (qmul_congr radius (.eqRefl _))

private def cap (K N : PTm n) : PTm n :=
  inverseBound (exponentNumerator K) (unit K) N one

ipra_subst cap [subst_inverseBound]

private def capBody : PTm 2 := cap (var 1) (succ (var 0))

/-- The sum of the original finite per-row bounds is a common bound
for every logarithmic Euler observation up to the cutoff. -/
def cutoffCap (X K : PTm n) : PTm n := ap2 (sumF capBody) X K

ipra_subst cutoffCap [subst_ap2]

private theorem weight_bounded (K p N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (weight K p N) (cap K N) one := by
  have cases : Γ ⊢[PRAAx] indicator N ≐ zero ⋎ indicator N ≐ one := by
    unfold indicator
    exact bit_cases _ _
  refine .orE cases ?_ ?_
  · exact bound_congr (weight_off_prime_powers K p N Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (zero_le _) MetricTactics.bounded_qzero)
  · let Δ := (indicator N ≐ one) :: Γ
    have he := (indicator_support (Γ := Δ) N Prf.hyp0).andE₂.andE₁
    have hb := inverse_sample_bound (Γ := Δ) p (exponentNumerator K) (unit K) N one
      (.andI (unit_positive K) (.andI hN.wk (le_refl one)))
    have res := bounded_product _ _ _ _ _ _ he (le_refl one) (radius_bounded one _ he) hb
    have pay := bounded_radius_mono_den (le_refl one) he
      (bound_congr (.eqRefl _) (one_mul (cap K N)) (Common.mul_one_right _) res)
    have on : Δ ⊢[PRAAx] weight K p N ≐ qmul (radiusPoint one (exponent N)) (inversePower K p N) :=
      sel_one Prf.hyp0
    exact bound_congr on.eqSymm (.eqRefl _) (.eqRefl _) pay

theorem cutoff_caps (X K p : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift X) ⟶
      bounded (inst2 weightBody (var 0) (Syn.shift (weightData K p))) (Syn.shift (cutoffCap X K)) one) := by
  ipra_enter [hi] using [subst_weightData, subst_cutoffCap]
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift X) :: Γ.map Fm.shift
  have h := term_le_sum capBody (x := Syn.shift K) hi
  have mono : Δ ⊢[PRAAx] le (cap (Syn.shift K) (succ i)) (cutoffCap (Syn.shift X) (Syn.shift K)) := by
    simpa only [capBody, inst2, subst_cap, PTm.subst_succ, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, cutoffCap, Δ, Syn.shift, i] using h
  exact bound_congr (weight_at (Syn.shift K) (Syn.shift p) i).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_one mono (weight_bounded _ _ _ (Common.one_le_succ _)))

def modulus : PTm n := num 18480
def residue : PTm n := num 9239

private def phaseCost (X K : PTm n) : PTm n :=
  X*(cutoffCap X K*(succ (count modulus)*cyclicProductBudget+one))

private def paidPrecision (X K s : PTm n) : PTm n := s+binaryLength (phaseCost X K)

/-- The character phase clock buys a distance of `2^-s` for the whole
finite sum, independently of the inverse-power observation clock. -/
def phaseClock (X K s : PTm n) : PTm n :=
  phasePrecisionFloor (columnPrecision modulus (paidPrecision X K s))

def classLogSum (X K p : PTm n) : PTm n :=
  classSum weightBody modulus residue X (weightData K p)

def signedLogSumAt (X K p c : PTm n) : PTm n :=
  sum (signedEulerBody weightBody) (succ (count modulus))
    (pairT X (parameters modulus residue c (weightData K p)))

def signedLogSum (X K p s : PTm n) : PTm n := signedLogSumAt X K p (phaseClock X K s)

/-- The exact character-first sum of the finite logarithmic Euler
weights approximates the scaled residue-class sum at the paid clock. -/
theorem paid_log_sum_at (X K p s c : PTm n) (hc : Γ ⊢[PRAAx] le (phaseClock X K s) c) :
    Γ ⊢[PRAAx] distanceBounded (signedLogSumAt X K p c) (classLogSum X K p) one (unit s) := by
  let q : PTm n := modulus
  let a : PTm n := residue
  let t := paidPrecision X K s
  let x := weightData K p
  ipra_rcases (ordinary_twist_class (Γ := Γ)) as ⟨hUnit, hSquare⟩
  have hq : Γ ⊢[PRAAx] le two q := by dsimp only [q, modulus]; ipra_le!
  have ha : Γ ⊢[PRAAx] le one a := by dsimp only [a, residue]; ipra_le!
  have haq : Γ ⊢[PRAAx] lt a q := by dsimp only [a, q, residue, modulus]; ipra_le!
  have raw := class_sum_through_characters weightBody q a c X x t (cutoffCap X K)
    hq ha haq hUnit hSquare hc (cutoff_caps X K p)
  have aligned := distance_congr (character_first_eq weightBody q a c X x) (.eqRefl _) (.eqRefl _) (.eqRefl _) raw
  have paid := (binary_length_correct (Γ := Γ) (phaseCost X K)).andE₁
  have cover : Γ ⊢[PRAAx] le (phaseCost X K*unit s) (one*unit t) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans
      ((pw_add two s (binaryLength (phaseCost X K))).eqSymm.eqTrans (one_mul _).eqSymm))
      (mul_le_mul_right (unit s) paid)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive t) (unit_positive s) cover aligned

theorem paid_log_sum (X K p s : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (signedLogSum X K p s) (classLogSum X K p) one (unit s) :=
  paid_log_sum_at X K p s _ (le_refl _)

#print axioms weight_at_prime_power
#print axioms paid_log_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionLogEulerRows
