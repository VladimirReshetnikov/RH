import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFiniteEulerMean
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSignedLocalMean

/-! The switched finite zeroth Euler observation at a variable rational
strict-right displacement. Its original two character moduli and finite
prefix are independent of the root and logarithm precisions. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderVariableFiniteEuler

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalHorner (qmul qmul_canonical ofGaussian_canonical subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalReciprocal (power_zero qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalFiniteSum (sum)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalFubini (column columnBody column_entry columnFirst)
open ComplexPhase (logSample)
open ComplexQuarticVariation (weight weightedPhase subst_weight)
open GeneratedExponentTables (count subst_count)
open RetainedCharacterColumnReindex (augmentedSample augmented_sample_retained augmented_sample_principal)
open ChangedLevelCharacterSamples (sample)
open RetainedEulerWeightedProduct (logWeight subst_logWeight)
open PrimeRemainderDirectTwistedFubini (matrix matrix_at_character_samples parameters subst_parameters weightedBody weighted_at character_first_eq)
open PrimeRemainderDirectTwistedColumn (signedColumn)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderTwistOrdinal (table)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrincipalRightVaryingConvolution (eulerOrderBody weighted_euler_body_at)
open RetainedVaryingEulerLogCutoff (orderData subst_orderData)
open RetainedVaryingEulerProduct (eulerHead)
open RetainedVaryingEulerCutoff (eulerBody euler_body_at)
open RetainedVaryingEulerCoefficient (eulerTerm)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalTaylorCommonHead (unitSample)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The zeroth Euler weight of the positive integer at a strict-right rate a/b. -/
def entryWeight (l K a b t : PTm n) : PTm n := qmul (logWeight l t) (weight K a b t)

ipra_subst entryWeight [subst_qmul,subst_logWeight,subst_weight]

def weightData (l K a b : PTm n) : PTm n := pairT (pairT l K) (pairT a b)

ipra_subst weightData [subst_pairT]

def weightBody : PTm 2 :=
  let z := var 1
  let clocks := fstT z
  let fraction := sndT z
  entryWeight (fstT clocks) (sndT clocks) (fstT fraction) (sndT fraction) (succ (var 0))

theorem weight_at (l K a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (weightData l K a b) ≐ entryWeight l K a b (succ i) := by
  let z := weightData l K a b
  have clocks : Γ ⊢[PRAAx] fstT z ≐ pairT l K := fst_pair _ _
  have fraction : Γ ⊢[PRAAx] sndT z ≐ pairT a b := snd_pair _ _
  simp only [inst2,weightBody,subst_entryWeight,subst_fstT,subst_sndT,PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (entryWeight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst clocks).eqTrans (fst_pair _ _),(congrSnd clocks).eqTrans (snd_pair _ _),
      (congrFst fraction).eqTrans (fst_pair _ _),(congrSnd fraction).eqTrans (snd_pair _ _),.eqRefl _]
    using [subst_entryWeight]

/-- The finite switched character observation, with the original totient normalizer. -/
def observedMean (q d c l K b m X : PTm n) : PTm n :=
  qmul (meanFactor q) (sum (weightedBody weightBody) X (parameters q d c (weightData l K (b+m) b)))

/-- Read each positive integer in the observed finite mean, with its original switched character column. -/
theorem observed_entry_at (q d c l K b m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody weightBody) i (parameters q d c (weightData l K (b+m) b)) ≐
      qmul (entryWeight l K (b+m) b (succ i)) (signedColumn q d c (succ i)) :=
  (weighted_at weightBody q d c (weightData l K (b+m) b) i).eqTrans
    (qmul_congr (weight_at l K (b+m) b i) (.eqRefl _))

/-- Exchange the entry-first and character-first presentations of the same finite observation. -/
theorem observed_mean_character_first (q d c l K b m X : PTm n) :
    Γ ⊢[PRAAx] observedMean q d c l K b m X ≐
      qmul (meanFactor q) (columnFirst (matrix weightBody) X (succ (count q))
        (parameters q d c (weightData l K (b+m) b))) :=
  qmul_congr (.eqRefl _) (character_first_eq weightBody q d c X _).eqSymm

private theorem phase_at_real (p b N : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ComplexPhase.sample p N zero zero b ≐ qone := by
  have orig := RetainedPhaseOrdinateRecoding.sample_scaled p N zero zero one b (le_refl one) hb
  have red : Γ ⊢[PRAAx] ComplexPhase.sample p N (zero*b) (zero*b) (one*b) ≐ ComplexPhase.sample p N zero zero b := by
    ipra_congr (ComplexPhase.sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p,.eqRefl N,zero_mul _,zero_mul _,one_mul _] using [ComplexPhase.subst_sample]
  exact (orig.eqTrans red).eqSymm.eqTrans (RawCharacterIntegralAnchor.zero_ordinate_phase p N)

private theorem weight_at_real (K p a b t : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] weightedPhase K p a b zero zero b t ≐ weight K a b t :=
  (qmul_congr (.eqRefl _) (phase_at_real p b t hb)).eqTrans
    (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K)))

/-- Multiplication by the observed real zeroth-order weight recovers the
original retained Euler summand on the real axis. -/
theorem retained_row_at_real (q o c l K p a b t : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (entryWeight l K a b t) (sample q o c t) ≐
      eulerTerm q o c l K p a b zero zero b t := by
  let Z := sample q o c t
  let L := logWeight l t
  let W := weight K a b t
  exact (qmul_associative L W Z).eqTrans
    (qmul_congr (.eqRefl _) ((qmul_commutative W Z).eqTrans (qmul_congr (.eqRefl _) (weight_at_real K p a b t hb).eqSymm)))

private theorem principal_row_at_real (q c l K p a b t : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (entryWeight l K a b t) (augmentedSample q c t (count q)) ≐
      qmul (logWeight l t) (unitDirichletRow q K p t a b zero zero b) := by
  let Z := unitSample q t
  let L := logWeight l t
  let W := weight K a b t
  have principal : Γ ⊢[PRAAx] augmentedSample q c t (count q) ≐ Z :=
    augmented_sample_principal q c t
  exact (qmul_congr (.eqRefl _) principal).eqTrans ((qmul_associative L W Z).eqTrans
    (qmul_congr (.eqRefl _) ((qmul_commutative W Z).eqTrans (qmul_congr (.eqRefl _) (weight_at_real K p a b t hb).eqSymm))))

private def lhsBody (principal : Bool) : PTm 2 := shiftBody (if principal then eulerOrderBody else eulerBody)

private def lhsData (principal : Bool) (q j c l K p a b : PTm n) : PTm n :=
  if principal then orderData l zero zero (PrincipalRightVaryingConvolution.data q l K p a b zero zero b)
  else RetainedVaryingEulerCutoff.data q j c l K p a b zero zero b

@[simp] private theorem subst_lhsData {m : ℕ} (principal : Bool) (σ : Fin n → PTm m) (q j c l K p a b : PTm n) :
    Syn.subst σ (lhsData principal q j c l K p a b) = lhsData principal (Syn.subst σ q) (Syn.subst σ j)
      (Syn.subst σ c) (Syn.subst σ l) (Syn.subst σ K) (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ b) := by
  cases principal <;> simp only [lhsData,Bool.false_eq_true,if_false,if_true,subst_orderData,
    PrincipalRightVaryingConvolution.subst_data,RetainedVaryingEulerCutoff.subst_data,PTm.subst_zero]

private theorem column_as_heads (principal : Bool) (q d c l K p a b X j : PTm n)
    (hj : Γ ⊢[PRAAx] if principal then j ≐ count q else lt j (count q))
    (hb : Γ ⊢[PRAAx] le one b) :
    let x := weightData l K a b
    Γ ⊢[PRAAx] column (matrix weightBody) j X (parameters q d c x) ≐
      qsub (sum (lhsBody principal) X (lhsData principal q j c l K p a b))
        (eulerHead (q*d) (entry (table q d) j) c l K p a b zero zero b X) := by
  intro x
  let F := lhsBody principal
  let G := shiftBody eulerBody
  let y := lhsData principal q j c l K p a b
  let z := RetainedVaryingEulerCutoff.data (q*d) (entry (table q d) j) c l K p a b zero zero b
  let M := matrix weightBody
  let v := parameters q d c x
  have rows : Γ ⊢[PRAAx] sum (columnBody M) X (pairT j v) ≐ sum (differenceBody F G) X (pairT y z) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
    simp only [F,G,y,z,v,x,Syn.shift,subst_pairT,subst_parameters,subst_lhsData,subst_weightData,
      RetainedVaryingEulerCutoff.subst_data,LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
      PrimeRemainderRealMeanRows.subst_table,PTm.subst_mul,PTm.subst_zero]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let t := succ i
    let Δ := lt i (sh X)::Γ.map Fm.shift
    let a' := sh a
    let b' := sh b
    let l' := sh l
    let K' := sh K
    let x' := weightData l' K' a' b'
    let Z := entryWeight l' K' a' b' t
    let o' := entry (table (sh q) (sh d)) (sh j)
    let y' := lhsData principal (sh q) (sh j) (sh c) l' K' (sh p) a' b'
    let z' := RetainedVaryingEulerCutoff.data (sh q*sh d) o' (sh c) l' K' (sh p) a' b' zero zero b'
    have hb' : Δ ⊢[PRAAx] le one b' := (Order.shift_one_le hb).wk
    have read : Δ ⊢[PRAAx] inst2 (columnBody M) i (pairT (sh j) (parameters (sh q) (sh d) (sh c) x')) ≐
        qsub (qmul Z (augmentedSample (sh q) (sh c) t (sh j))) (qmul Z (sample (sh q*sh d) o' (sh c) t)) :=
      (column_entry M i (sh j) _).eqTrans ((matrix_at_character_samples weightBody i (sh j) (sh q) (sh d) (sh c) x').eqTrans
        ((qmul_congr (weight_at l' K' a' b' i) (.eqRefl _)).eqTrans (multiplication_difference _ _ _).eqSymm))
    have right : Δ ⊢[PRAAx] qmul Z (sample (sh q*sh d) o' (sh c) t) ≐ inst2 G i z' := by
      rw [inst2_shiftBody]
      exact (retained_row_at_real (sh q*sh d) o' (sh c) l' K' (sh p) a' b' t hb').eqTrans
        ((euler_body_at (sh q*sh d) o' (sh c) l' K' (sh p) a' b' zero zero b' t).eqSymm)
    have left : Δ ⊢[PRAAx] qmul Z (augmentedSample (sh q) (sh c) t (sh j)) ≐ inst2 F i y' := by
      unfold F lhsBody
      rw [inst2_shiftBody]
      cases principal
      · have hj' : Δ ⊢[PRAAx] lt (sh j) (count (sh q)) := by
          simpa only [sh,Syn.shift,subst_count] using (Order.shift_lt hj).wk
        exact (qmul_congr (.eqRefl Z) (augmented_sample_retained (sh q) (sh c) t (sh j) hj')).eqTrans
          ((retained_row_at_real (sh q) (sh j) (sh c) l' K' (sh p) a' b' t hb').eqTrans
            (euler_body_at (sh q) (sh j) (sh c) l' K' (sh p) a' b' zero zero b' t).eqSymm)
      · have eq : Γ ⊢[PRAAx] j ≐ count q := hj
        have hj' : Δ ⊢[PRAAx] sh j ≐ count (sh q) := by
          simpa only [sh,Syn.shift,Fm.shift,Fm.subst_eq,subst_count] using eq.shift.wk
        have swap : Δ ⊢[PRAAx] augmentedSample (sh q) (sh c) t (sh j) ≐ augmentedSample (sh q) (sh c) t (count (sh q)) := by
          ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
            with [.eqRefl _,.eqRefl _,.eqRefl _,hj'] using [RetainedCharacterColumnReindex.subst_augmentedSample]
        have powerOne : Δ ⊢[PRAAx] qmul (GaussianRationalReciprocal.power (logSample l' t) zero)
            (qmul (logWeight l' t) (unitDirichletRow (sh q) K' (sh p) t a' b' zero zero b')) ≐
            qmul (logWeight l' t) (unitDirichletRow (sh q) K' (sh p) t a' b' zero zero b') :=
          (qmul_congr (power_zero _) (.eqRefl _)).eqTrans ((qmul_commutative qone _).eqTrans (qmul_one_right _ (qmul_canonical _ _)))
        exact (qmul_congr (.eqRefl Z) swap).eqTrans
          ((principal_row_at_real (sh q) (sh c) l' K' (sh p) a' b' t hb').eqTrans
            (((weighted_euler_body_at (Γ := Δ) (sh q) l' K' (sh p) a' b' zero zero b' zero zero t).eqTrans powerOne).eqSymm))
    exact read.eqTrans ((qsub_congr left right).eqTrans (difference_body_at F G i y' z').eqSymm)
  exact rows.eqTrans (finite_sum_difference F G X y z)

/-- The retained column has the original Euler prefixes for its paired moduli. -/
theorem retained_column_readback (q d c l K p a b X j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (count q)) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] column (matrix weightBody) j X (parameters q d c (weightData l K a b)) ≐
      qsub (eulerHead q j c l K p a b zero zero b X)
        (eulerHead (q*d) (entry (table q d) j) c l K p a b zero zero b X) :=
  column_as_heads false q d c l K p a b X j hj hb

/-- The last augmented column pairs the principal prefix with the original retained twist. -/
theorem principal_column_readback (q d c l K p a b X : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] column (matrix weightBody) (count q) X (parameters q d c (weightData l K a b)) ≐
      qsub (eulerPrefix q l K p a b zero zero b X zero)
        (eulerHead (q*d) (entry (table q d) (count q)) c l K p a b zero zero b X) :=
  column_as_heads true q d c l K p a b X (count q) (.eqRefl _) hb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderVariableFiniteEuler
