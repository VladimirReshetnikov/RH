import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendreSampleReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterProgressionColumn
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeTable

/-! A signed comparison using only the original augmented ordinals at q.
Their actual twists are taken from the product table. -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDirectTwistedColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry subst_sequence)
open GaussianRationalHorner (qadd qmul qzero ofGaussian_canonical qadd_canonical positive_product)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr qadd_congr qzero_add qone_canonical)
open GaussianRationalMetric (qsub qnegative qnegative_canonical bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric distance_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one multiplication_difference)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianFastValueCut (difference_identity distance_difference_same)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open CharacterHalfTurnReadback (halfTurnClock)
open ChangedLevelCharacterSamples (sample subst_sample)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderLegendreSampleReadback (signedQuadraticValue twistPhaseClock twist_sample_signed)
open PrimeRemainderHarmonicBound (twistedResidue)
open PrimeRemainderEulerWeightReadback (natural_congr)
open RetainedCharacterColumn (characterColumn)
open RetainedCharacterColumnReindex (sampleBody sample_body_at augmented_sum)
open RetainedCharacterProgressionColumn (progressionValue residueBit residue_iff_identity column_against_progression_relative)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def input (q d p t : PTm n) : PTm n := pairT (pairT q d) (pairT p t)

ipra_subst input [subst_pairT]

private theorem subst_table {m : ℕ} (σ : Fin n → PTm m) (q d : PTm n) :
    Syn.subst σ (table q d) = table (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [table,subst_sequence,subst_pairT,subst_count,PTm.subst_succ]

private def twistedRow (q d p t a : PTm n) : PTm n := sample (q*d) (entry (table q d) a) p t

ipra_subst twistedRow [subst_sample,subst_entry,subst_table,PTm.subst_mul]

/-- Only the original augmented ordinals are folded. The value at each
row is read from the corresponding generated twist ordinal at q*d. -/
def twistedBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  twistedRow (fstT u) (sndT u) (fstT v) (sndT v) (var 0)

private theorem twisted_at (q d p t a : PTm n) :
    Γ ⊢[PRAAx] inst2 twistedBody a (input q d p t) ≐ twistedRow q d p t a := by
  let z := input q d p t
  have l : Γ ⊢[PRAAx] fstT z ≐ pairT q d := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT z ≐ pairT p t := snd_pair _ _
  simp only [twistedBody,inst2,subst_twistedRow,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (twistedRow (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst l).eqTrans (fst_pair _ _),(congrSnd l).eqTrans (snd_pair _ _),
      (congrFst r).eqTrans (fst_pair _ _),(congrSnd r).eqTrans (snd_pair _ _),.eqRefl _]
    using [subst_twistedRow]

def twistedColumn (q d p t : PTm n) : PTm n := sum twistedBody (succ (count q)) (input q d p t)

def signedColumn (q d p t : PTm n) : PTm n := qsub (characterColumn q p t) (twistedColumn q d p t)

def twistCost : PTm n := pw (num 3) (num 8)+cyclicProductBudget

private theorem subst_twistCost {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (twistCost : PTm n) = twistCost := by
  simp only [twistCost,cyclicProductBudget,CharacterRootWrappedProduct.wrapBudget,
    CharacterRootPhaseCutoffs.productBudget,pw,subst_ap2,PTm.subst_num,PTm.subst_mul,PTm.subst_add,
    two,one,PTm.subst_succ,PTm.subst_zero]

private theorem subst_sign {m : ℕ} (σ : Fin n → PTm m) (d t : PTm n) :
    Syn.subst σ (signedQuadraticValue d t) = signedQuadraticValue (Syn.subst σ d) (Syn.subst σ t) := by
  simp only [signedQuadraticValue,GaussianRationalMetric.subst_qsub,NonprincipalExponentCoefficient.subst_naturalPoint,subst_inst2]

/-- Compare the sum of the actual twist values with multiplication of
the whole original column by one literal signed quadratic factor. -/
theorem twisted_column_comparison (q d p t s : PTm n)
    (ht : Γ ⊢[PRAAx] le one t)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hp : Γ ⊢[PRAAx] le (twistPhaseClock d s) p) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (signedQuadraticValue d t) (characterColumn q p t)) (twistedColumn q d p t)
      (succ (count q)*twistCost) (pw two s) := by
  let C := succ (count q)
  let E := pw two s
  let S := signedQuadraticValue d t
  let z := RetainedCharacterColumnReindex.data q p t zero
  let y := input q d p t
  let f := multiplyBody sampleBody
  have rows : Γ ⊢[PRAAx] termsDistance f twistedBody C (pairT S z) y twistCost E := by
    refine .allI (.impI ?_)
    let sh (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let q' := sh q
    let d' := sh d
    let p' := sh p
    let t' := sh t
    let s' := sh s
    let S' := signedQuadraticValue d' t'
    let z' := RetainedCharacterColumnReindex.data q' p' t' zero
    let Δ := lt i (succ (count q'))::Γ.map Fm.shift
    have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
    have ht' : Δ ⊢[PRAAx] le one t' := (Order.shift_one_le ht).wk
    have hd' : Δ ⊢[PRAAx] Primes.prime d' := (Fermat.prime_shift hd).wk
    have ho' : Δ ⊢[PRAAx] par d' ≐ one := by
      simpa only [d',sh,Fm.shift,Syn.shift,Fm.subst_eq,par,subst_ap1,one,PTm.subst_succ,PTm.subst_zero] using ho.shift.wk
    have hc' : Δ ⊢[PRAAx] gcd q' d' ≐ one := by
      simpa only [q',d',sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_gcd',one,PTm.subst_succ,PTm.subst_zero] using hc.shift.wk
    have hp' : Δ ⊢[PRAAx] le (twistPhaseClock d' s') p' := by
      simpa only [d',s',p',sh,Fm.shift,Syn.shift,subst_le,twistPhaseClock,PTm.subst_add,subst_phasePrecisionFloor,
        halfTurnClock,GaussianRootSchedule.subst_binaryLength,CharacterCyclicRootMultiplication.cyclicProductBudget,
        CharacterRootWrappedProduct.wrapBudget,CharacterRootPhaseCutoffs.productBudget,
        CharacterRootQuarterSeparation.halfTurnDenominator,CharacterRootQuarterSeparation.halfTurnPrecision,
        CharacterRootQuarterFactors.separationFactor,CharacterRootQuarterProduct.fourthPowerBudget,RawExponentTableProgram.subst_totientT,PTm.subst_mul,
        pw,subst_ap2,PTm.subst_num,one,two,PTm.subst_succ,PTm.subst_zero] using hp.shift.wk
    have first := (multiply_body_at (Γ := Δ) sampleBody S' i z').eqTrans
      ((qmul_congr (.eqRefl S') (sample_body_at q' p' t' zero i)).eqTrans (qmul_commutative _ _))
    have row : Δ ⊢[PRAAx] distanceBounded (inst2 f i (pairT S' z'))
        (inst2 twistedBody i (input q' d' p' t')) twistCost (pw two s') :=
      distance_congr first.eqSymm (twisted_at q' d' p' t' i).eqSymm (.eqRefl _) (.eqRefl _)
        (twist_sample_signed q' d' i p' t' s' ht' hq' hd' ho' hc' Prf.hyp0 hp')
    simpa only [Δ,i,q',d',p',t',s',S',z',C,E,S,z,y,f,sh,Syn.shift,subst_input,subst_pairT,subst_count,
      RetainedCharacterColumnReindex.subst_data,subst_sign,subst_twistCost,pw,subst_ap2,
      one,two,PTm.subst_succ,PTm.subst_zero] using row
  have left : Γ ⊢[PRAAx] sum f C (pairT S z) ≐ qmul S (characterColumn q p t) :=
    (sum_multiply sampleBody S C z).eqTrans
    (qmul_congr (.eqRefl S) (augmented_sum q p t zero))
  exact distance_congr left (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance f twistedBody C (pairT S z) y twistCost E (unit_positive s) rows)

private theorem natural_point_bridge (a : PTm n) : Γ ⊢[PRAAx]
    GaussianRationalNaturalScale.naturalPoint a ≐ naturalPoint a := PrincipalMeanFreeTable.natural_radius a

private theorem natural_add (a b : PTm n) : Γ ⊢[PRAAx] qadd (naturalPoint a) (naturalPoint b) ≐ naturalPoint (a+b) :=
  (qadd_congr (natural_point_bridge a).eqSymm (natural_point_bridge b).eqSymm).eqTrans
    ((GaussianRationalNaturalScale.natural_point_add a b).eqTrans (natural_point_bridge (a+b)))

private theorem natural_product (a b : PTm n) : Γ ⊢[PRAAx]
    qmul (naturalPoint a) (naturalPoint b) ≐ naturalPoint (a*b) :=
  (qmul_congr (natural_point_bridge a).eqSymm (natural_point_bridge b).eqSymm).eqTrans
    ((GaussianRationalNaturalScale.natural_point_mul a b).eqTrans (natural_point_bridge (a*b)))

private def complement (d t : PTm n) : PTm n := monus one (inst2 quadP t d)+inst2 quadM t d

private theorem complement_read (d t : PTm n) :
    Γ ⊢[PRAAx] qsub qone (signedQuadraticValue d t) ≐ naturalPoint (complement d t) := by
  let P := inst2 quadP t d
  let M := inst2 quadM t d
  let U := monus one P
  let a := naturalPoint P
  let b := naturalPoint M
  let c := naturalPoint U
  have hp : Γ ⊢[PRAAx] le P one :=
    le_trans (le_congr (.eqRefl _) (qc_quad_split t d) (le_add_right P M)) (Common.eqb_le_one _ _)
  have sum : Γ ⊢[PRAAx] qone ≐ qadd c a :=
    (natural_congr ((eq_add_of_le hp).eqTrans (add_comm P U))).eqTrans (natural_add U P).eqSymm
  have removePos : Γ ⊢[PRAAx] qsub qone a ≐ c :=
    (qsub_congr sum (.eqRefl _)).eqTrans
      (GaussianReciprocalHorner.qsub_add_cancel c a (ofGaussian_canonical _ _ (le_refl _)))
  have removeZero : Γ ⊢[PRAAx] qsub qzero b ≐ qnegative b := qzero_add _ (qnegative_canonical _)
  have negNeg : Γ ⊢[PRAAx] qnegative (qnegative b) ≐ b :=
    GaussianDeterminantSignTransport.negative_involution b (ofGaussian_canonical _ _ (le_refl _))
  have result : Γ ⊢[PRAAx] qsub c (qnegative b) ≐ naturalPoint (U+M) :=
    (qadd_congr (.eqRefl c) negNeg).eqTrans (natural_add U M)
  exact (qsub_congr (qsub_zero_right qone qone_canonical).eqSymm (.eqRefl _)).eqTrans
    ((difference_identity qone qzero a b).eqTrans ((qsub_congr removePos removeZero).eqTrans result))

private theorem complement_bound (d t : PTm n) :
    Γ ⊢[PRAAx] bounded (qsub qone (signedQuadraticValue d t)) two one := by
  let M := inst2 quadM t d
  have hm : Γ ⊢[PRAAx] le M one :=
    le_trans (le_congr (.eqRefl _) (qc_quad_split t d) (le_add_left M (inst2 quadP t d))) (Common.eqb_le_one _ _)
  have h : Γ ⊢[PRAAx] le (complement d t) two :=
    le_congr (.eqRefl _) (succ_eq_add_one one).eqSymm (add_le_add₂ (Common.monus_le_self one (inst2 quadP t d)) hm)
  exact GaussianRationalReciprocal.bound_congr (complement_read d t).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_one h (CharacterPiRadius.natural_point_bounded (complement d t)))

private theorem on_residue (q t : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] residueBit t q ≐ eqb (rem t q) (rem one q) := by
  refine (eq_or_ne (rem t q) (rem one q)).orE ?_ ?_
  · exact (eqb_of_eq ((residue_iff_identity t q ht.wk hq.wk).iffMpr Prf.hyp0)).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
  · have no : neg (rem t q ≐ rem one q)::Γ ⊢[PRAAx] neg (rem (monus t one) q ≐ zero) :=
      .impI (.impE Prf.hyp0.wk ((residue_iff_identity t q ht.wk.wk hq.wk.wk).iffMp Prf.hyp0))
    exact (eqb_of_ne no).eqTrans (eqb_of_ne Prf.hyp0).eqSymm

private theorem signed_reference (q d t : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] qmul (qsub qone (signedQuadraticValue d t)) (progressionValue q t) ≐
      naturalPoint (succ (count q)*twistedResidue d q t) := by
  let C := succ (count q)
  let V := eqb (rem t q) (rem one q)
  let U := complement d t
  have choose := natural_congr (congrMul (.eqRefl C) (on_residue q t hq ht))
  have e : Γ ⊢[PRAAx] U*(C*V) ≐ C*twistedResidue d q t := by
    change Γ ⊢[PRAAx] U*(C*V) ≐ C*(V*U)
    ipra_ring
  exact (qmul_congr (complement_read d t) choose).eqTrans
    ((natural_product U (C*V)).eqTrans (natural_congr e))

/-- Direct normalized count comparison. After dividing by the one
augmented count the dyadic error has an absolute numerator. -/
theorem signed_column_comparison (q d p t s : PTm n)
    (ht : Γ ⊢[PRAAx] le one t)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hp : Γ ⊢[PRAAx] le (twistPhaseClock d s) p)
    (hr : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q s)) p) :
    let C := succ (count q)
    Γ ⊢[PRAAx] distanceBounded (signedColumn q d p t) (naturalPoint (C*twistedResidue d q t))
      (C*(twistCost+two)) (pw two s) := by
  intro C
  let O := characterColumn q p t
  let T := twistedColumn q d p t
  let S := signedQuadraticValue d t
  let E := pw two s
  let Z := qsub qone S
  have hE : Γ ⊢[PRAAx] le one E := unit_positive s
  have compared := twisted_column_comparison q d p t s ht hq hd ho hc hp
  have exactO : Γ ⊢[PRAAx] GaussianRationalHorner.canonical O := qadd_canonical _ _
  have factor : Γ ⊢[PRAAx] qsub O (qmul S O) ≐ qmul Z O :=
    (qsub_congr (qmul_one_right O exactO).eqSymm (qmul_commutative S O)).eqTrans
      ((multiplication_difference O qone S).eqTrans (qmul_commutative _ _))
  have left : Γ ⊢[PRAAx] distanceBounded (signedColumn q d p t) (qmul Z O) (C*twistCost) E :=
    distance_congr (.eqRefl _) factor (zero_add _) (.eqRefl _)
      (distance_difference_same O T O (qmul S O) zero (C*twistCost) E hE (distance_refl_zero O E hE)
        (distance_symmetric _ _ _ _ hE compared))
  have right : Γ ⊢[PRAAx] distanceBounded (qmul Z O) (qmul Z (progressionValue q t)) (two*C) E :=
    distance_mul_left_one hE (complement_bound d t) (column_against_progression_relative q p t s hq ht hr)
  exact distance_congr (.eqRefl _) (signed_reference q d t hq ht)
    (by ipra_ring) (.eqRefl _) (distance_triangle_same _ _ _ _ _ _ hE left right)

def normalizedSignedColumn (q d p t : PTm n) : PTm n :=
  qmul (radiusPoint one (succ (count q))) (signedColumn q d p t)

/-- The one-count normalized direct comparison has a dyadic
approximation budget independent of both moduli. -/
theorem normalized_signed_column_comparison (q d p t s : PTm n)
    (ht : Γ ⊢[PRAAx] le one t)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hp : Γ ⊢[PRAAx] le (twistPhaseClock d s) p)
    (hr : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q s)) p) :
    Γ ⊢[PRAAx] distanceBounded (normalizedSignedColumn q d p t) (naturalPoint (twistedResidue d q t))
      (twistCost+two) (pw two s) := by
  let C := succ (count q)
  let E := pw two s
  let B := (twistCost : PTm n)+two
  let T := twistedResidue d q t
  let R := radiusPoint one C
  have hpC : Γ ⊢[PRAAx] le one C := Common.one_le_succ _
  have hpE : Γ ⊢[PRAAx] le one E := unit_positive s
  have inv : Γ ⊢[PRAAx] qmul R (naturalPoint C) ≐ qone := by
    change Γ ⊢[PRAAx] qmul (radiusPoint one C) (radiusPoint C one) ≐ qone
    exact (radius_multiply _ _ _ _ hpC (le_refl one)).eqTrans
      ((radius_congr (one_mul C) (Common.mul_one_right C)).eqTrans
        (GaussianRationalTravelScaling.diagonal_point C hpC))
  have exactRight : Γ ⊢[PRAAx] qmul R (naturalPoint (C*T)) ≐ naturalPoint T :=
    (qmul_congr (.eqRefl _) (natural_product C T).eqSymm).eqTrans
      ((GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr inv (.eqRefl _)).eqTrans
          ((qmul_commutative _ _).eqTrans (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl _))))))
  have old : Γ ⊢[PRAAx] distanceBounded (signedColumn q d p t) (naturalPoint (C*T)) (C*B) E :=
    signed_column_comparison q d p t s ht hq hd ho hc hp hr
  have scaled := distance_congr (.eqRefl _) exactRight (one_mul _) (.eqRefl _)
    (distance_mul_left hpC hpE (radius_bounded one C hpC) old)
  exact distance_radius_mono _ _ (C*B) (C*E) B E (positive_product _ _ hpC hpE) hpE
    (le_of_eq_add (d := zero) (by ipra_ring)) scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDirectTwistedColumn
