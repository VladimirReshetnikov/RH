import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPrimeSignSum
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionCandidateGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalChoice
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumReversal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalSumMajorant

/-! The exact reciprocal prefix used by the detector dominates the
Gaussian class prime sum after the character-cardinality multiplier. -/

set_option autoImplicit false
set_option maxRecDepth 1024

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionCandidateCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (qzero qmul scalar_congr)
open GaussianRationalMetric (bounded comparison_to_cleared)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalSumMajorant (majorized from_representation termsMajorized sum_majorized)
open GaussianPositiveRealArithmetic (numerator natural_representation)
open GaussianEuclideanDistanceName (fraction fraction_represents subst_fraction)
open RationalArithmetic (add multiply represents subst_multiply)
open RationalRepresentations (represents_multiply represents_self)
open RationalArgmin (rationalLE rationalLE_congr denominator_positive)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalFiniteSum (term)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_represents subst_natCode)
open GaussianRationalLinearProduct (scalar_zero_add)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open GeneratedExponentTables (count subst_count)
open RetainedCharacterInvolutionColumn (classValue)
open RetainedInvolutionWeightedSum (classBody class_body_at)
open OrdinaryEulerPrimeProjection (primeWeight primeWeightBody primeWeightData subst_primeWeightData prime_weight_at)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionPrimeSignSum (classPrimeSum)
open OrdinaryInvolutionCandidateGuards (prime_in_class_is_candidate)
open TwistChoiceSelection (candidateBit candidateBody candidate_body_at subst_candidateBit)
open TwistThetaExcludedMass (reciprocalBody row_fraction)
open TwistThetaReciprocalChoice (reciprocalMass)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cardinality : PTm n := succ (count modulus)

private def positiveRows : PTm 2 := offB (reciprocalBody candidateBody)

private theorem candidate_zero (x : PTm n) : Γ ⊢[PRAAx] candidateBit zero x ≐ zero := by
  have h7 : Γ ⊢[PRAAx] lt zero (num 7 : PTm n) := by ipra_le!
  have no := (Common.congrEqb (LeanProofs.IPRA.rem_zero (Γ := Γ) (num 8)) (.eqRefl (num 7))).eqTrans
    (eqb_zero_of_lt h7)
  unfold candidateBit
  exact (congrMul (.eqRefl _) (congrMul (.eqRefl _) (congrMul no (.eqRefl _)))).eqTrans (by ipra_ring)

private theorem zero_product (z : PTm n) : Γ ⊢[PRAAx] multiply (natCode zero) z ≐ natCode zero := by
  have rep := represents_multiply (Γ := Γ) (natCode zero) z _ _ _ _
    (natCode_represents zero) (represents_self z)
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one)) rep (natCode_represents zero)
    (RationalAlgebra.positive_product (le_refl one) (denominator_positive z)) (le_refl one)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem reciprocal_head_zero (x : PTm n) :
    Γ ⊢[PRAAx] term (reciprocalBody candidateBody) zero x ≐ natCode zero := by
  have read : Γ ⊢[PRAAx] term (reciprocalBody candidateBody) zero x ≐
      multiply (natCode (candidateBit zero x)) (fraction one zero) := by
    simp only [term, reciprocalBody, inst2, subst_multiply, subst_natCode, subst_fraction,
      Syn.subst_var, Matrix.cons_val_zero, PTm.subst_succ, PTm.subst_zero, subst_candidateBit, Matrix.cons_val_one, one]
    exact .eqRefl _
  exact read.eqTrans ((RationalAlgebra.multiply_congr (natCode_congr (candidate_zero x)) (.eqRefl _)).eqTrans
    (zero_product _))

private theorem positive_prefix (M x : PTm n) :
    Γ ⊢[PRAAx] reciprocalMass candidateBody M x ≐ RationalFiniteSum.sum positiveRows M (pairT one x) :=
  (RationalSumReversal.sum_first _ _ _).eqTrans
    ((RationalAlgebra.add_congr (reciprocal_head_zero x) (.eqRefl _)).eqTrans
      (scalar_zero_add _ (RationalFiniteSum.sum_well_formed _ _ _)))

private theorem positive_row_at (i x : PTm n) :
    Γ ⊢[PRAAx] term positiveRows i (pairT one x) ≐ fraction (candidateBit (succ i) x) (succ i) := by
  have index : Γ ⊢[PRAAx] one+i ≐ succ i := (add_comm _ _).eqTrans (succ_eq_add_one i).eqSymm
  have read := inst2_offB_pair (Γ := Γ) (reciprocalBody candidateBody) i one x
  have shift := congrInst2 (reciprocalBody candidateBody) index (.eqRefl x)
  rw [← candidate_body_at]
  exact read.eqTrans (shift.eqTrans (row_fraction candidateBody (succ i) x (Common.one_le_succ i)))

private def classRow (L a b i : PTm n) : PTm n :=
  qmul (primeWeight L a b i) (classValue modulus residue i)

private theorem class_natural (i : PTm n) :
    Γ ⊢[PRAAx] classValue modulus residue i ≐ naturalPoint (cardinality*eqb (rem i modulus) residue) := .eqRefl _

private theorem class_value_as (i k : PTm n)
    (h : Γ ⊢[PRAAx] cardinality*eqb (rem i modulus) residue ≐ k) :
    Γ ⊢[PRAAx] classValue modulus residue i ≐ naturalPoint k := by
  refine (class_natural i).eqTrans ?_
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h] using [subst_naturalPoint]

private theorem class_natural_zero : Γ ⊢[PRAAx] naturalPoint (zero : PTm n) ≐ qzero :=
  GaussianRationalHorner.canonical_unique _ _ _ one
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one))
    GaussianRationalSyntheticDivision.qzero_canonical (le_refl one)
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl one)) (GaussianRationalHorner.zero_represents one)

private theorem class_point_bound (L a b i data : PTm n)
    (hI : Γ ⊢[PRAAx] le one i) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] bounded (classRow L a b i)
      (cardinality*candidateBit i (TwistChoiceSelection.parameters modulus residue data)) i := by
  let N : PTm n := cardinality
  let X := TwistChoiceSelection.parameters modulus residue data
  have zeroBound : Γ ⊢[PRAAx] bounded (qzero : PTm n) (N*candidateBit i X) i :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) hI (le_congr (zero_mul i).eqSymm (.eqRefl _) (zero_le _))
      MetricTactics.bounded_qzero
  ipra_rcases (isP_01 i) as off | on with [hI, hb, ha, zeroBound]
  · have gone := (qmul_congr (sel_zero (a := ComplexQuarticVariation.weight L a b i) (d := qzero) off)
      (.eqRefl (classValue modulus residue i))).eqTrans (qmul_zero_left _)
    exact bound_congr gone.eqSymm (.eqRefl _) (.eqRefl _) zeroBound
  · ipra_rcases (Common.eqb_zero_or_one (rem i modulus) residue) as outside | within with [hI, hb, ha, zeroBound, on]
    · have val := (class_value_as i zero ((congrMul (.eqRefl N) outside).eqTrans (mul_zero N))).eqTrans
        class_natural_zero
      have gone := (qmul_congr (.eqRefl (primeWeight L a b i)) val).eqTrans (qmul_zero_right _)
      exact bound_congr gone.eqSymm (.eqRefl _) (.eqRefl _) zeroBound
    · have val := class_value_as i N ((congrMul (.eqRefl N) within).eqTrans (Common.mul_one_right N))
      have mark := prime_in_class_is_candidate i data (prime_of_isP on) (Common.eq_of_eqb within)
      have weight := OrdinaryEulerRealWeight.weight_reciprocal_bound L a b i hI hb ha
      have p := bounded_product_one_right hI weight (CharacterPiRadius.natural_point_bounded N)
      have read := qmul_congr (sel_one (a := ComplexQuarticVariation.weight L a b i) (d := qzero) on) val
      exact bound_congr read.eqSymm ((one_mul N).eqTrans ((congrMul (.eqRefl N) mark).eqTrans (Common.mul_one_right N)).eqSymm)
        (.eqRefl _) p

private theorem scaled_row_rep (i x : PTm n) :
    Γ ⊢[PRAAx] represents (term (scaledBody positiveRows) i (pairT (fraction cardinality one) (pairT one x)))
      (ZT.ofNat (cardinality*candidateBit (succ i) x)) (succ i) := by
  let N : PTm n := cardinality
  let k := succ i
  let c := fraction N one
  let m := candidateBit k x
  have read := (scaled_term (Γ := Γ) positiveRows i c (pairT one x)).eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl c) (positive_row_at i x))
  have rep := represents_multiply (Γ := Γ) c (fraction m k) _ _ _ _
    (fraction_represents N one (le_refl one)) (fraction_represents m k (Common.one_le_succ i))
  exact scalar_congr read.eqSymm (by apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_ofNat]; ipra_simps; ring) (one_mul k) rep

/-- The class prime cutoff uses the same reciprocal candidates as the
weighted detector. Its Gaussian mass is at most the detector cap times
the number of character columns. -/
theorem class_bounded_of_candidate_cap (M L a b data A : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h : Γ ⊢[PRAAx] rationalLE (reciprocalMass candidateBody M
      (TwistChoiceSelection.parameters modulus residue data)) (fraction A one)) :
    Γ ⊢[PRAAx] bounded (classPrimeSum M L a b) (cardinality*A) one := by
  let N : PTm n := cardinality
  let c := fraction N one
  let x := TwistChoiceSelection.parameters modulus residue data
  let z := primeWeightData L a b
  let y := RetainedInvolutionWeightedSum.parameters modulus residue zero z
  let F := classBody primeWeightBody
  let G := scaledBody positiveRows
  let d := pairT c (pairT one x)
  let v := RationalFiniteSum.sum G M d
  have rows : Γ ⊢[PRAAx] termsMajorized F G M y d := by
    unfold termsMajorized
    ipra_enter [_hi] with [hb, ha] using [y, z, d, c, x, N, cardinality, modulus, residue, subst_pairT,
      subst_count, subst_fraction, subst_primeWeightData, RetainedInvolutionWeightedSum.subst_parameters]
    let i : PTm (n+1) := var 0
    let k := succ i
    let data' := Syn.shift data
    let x' := TwistChoiceSelection.parameters modulus residue data'
    let z' := primeWeightData (Syn.shift L) (Syn.shift a) (Syn.shift b)
    let Δ := lt i (Syn.shift M) :: Γ.map Fm.shift
    let w := term (scaledBody positiveRows) i (pairT (fraction cardinality one) (pairT one x'))
    let C := cardinality*candidateBit k x'
    have read := (class_body_at (Γ := Δ) primeWeightBody modulus residue z' i).eqTrans
      (qmul_congr (prime_weight_at (Syn.shift L) (Syn.shift a) (Syn.shift b) i) (.eqRefl _))
    have raw := scaled_row_rep (Γ := Δ) i x'
    have sign := GaussianRationalL1.nonnegative_of_representation w C k (Common.one_le_succ i) raw
    have cap := class_point_bound (Syn.shift L) (Syn.shift a) (Syn.shift b) k data' (Common.one_le_succ i) hb ha
    exact from_representation _ _ C k (Common.one_le_succ i) sign raw
      (bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) cap)
  have maj := sum_majorized F G M y d rows
  have scaled := (sum_homogeneous (Γ := Γ) positiveRows M c (pairT one x)).eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl _) (positive_prefix M x).eqSymm)
  have sign := GaussianRationalL1.nonnegative_of_representation (Γ := Γ) c N one (le_refl one) (fraction_represents N one (le_refl one))
  have order := rationalLE_congr scaled.eqSymm (.eqRefl _)
    (RationalArithmetic.multiply_monotone c _ _ sign h)
  have capRep : Γ ⊢[PRAAx] represents (multiply c (fraction A one)) (ZT.ofNat (N*A)) one :=
    scalar_congr (.eqRefl _) (by apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_ofNat]; ipra_simps) (one_mul one)
      (represents_multiply c (fraction A one) _ _ _ _ (fraction_represents N one (le_refl one))
        (fraction_represents A one (le_refl one)))
  have clear := comparison_to_cleared v _ (numerator v) (N*A) (denominatorOf v) one
    (natural_representation v maj.andE₁) capRep order
  exact bounded_radius_mono _ _ _ _ _ (denominator_positive v) (le_refl one)
    (le_congr (mul_comm one (numerator v)) (.eqRefl _) clear) maj.andE₂

#print axioms class_bounded_of_candidate_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionCandidateCap
