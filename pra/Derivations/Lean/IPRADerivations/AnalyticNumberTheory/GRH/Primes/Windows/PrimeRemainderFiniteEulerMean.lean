import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDirectTwistedFubini
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealMeanRows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingMomentName
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterIntegralAnchor
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerOrdinateRecoding

/-! Read the switched finite zeroth-order matrix as the difference of
actual strict-right Euler prefixes at the two original moduli. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalHorner (qmul qmul_canonical ofGaussian_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalReciprocal (power_zero qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalFiniteSum (sum)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalMatrixFiniteSums (negativeBody sum_negative)
open GaussianRationalFubini (column columnBody column_entry)
open ComplexPhase (logSample)
open ComplexQuarticVariation (weight weightedPhase)
open GeneratedExponentTables (count subst_count)
open RetainedCharacterColumnReindex (augmentedSample augmented_sample_retained augmented_sample_principal)
open ChangedLevelCharacterSamples (sample)
open RetainedEulerWeightedProduct (logWeight)
open PrimeRemainderDirectTwistedFubini (matrix matrix_at_character_samples parameters subst_parameters observedBody)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderSignedEulerPrefix (observedWeight subst_observedWeight)
open SignedGammaWindowSelection.Grid (scalarAt)
open GaussianHarmonicLogarithmName (clock subst_clock)
open PrimeRemainderEulerWeightReadback (realEulerRow subst_realEulerRow)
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

private theorem phase_at_real (p b N : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ComplexPhase.sample p N zero zero b ≐ qone := by
  have orig := RetainedPhaseOrdinateRecoding.sample_scaled p N zero zero one b (le_refl one) hb
  have red : Γ ⊢[PRAAx] ComplexPhase.sample p N (zero*b) (zero*b) (one*b) ≐ ComplexPhase.sample p N zero zero b := by
    ipra_congr (ComplexPhase.sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p,.eqRefl N,zero_mul _,zero_mul _,one_mul _] using [ComplexPhase.subst_sample]
  exact (orig.eqTrans red).eqSymm.eqTrans (RawCharacterIntegralAnchor.zero_ordinate_phase p N)

private theorem weight_at_real (K p b t : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] weightedPhase K p (succ b) b zero zero b t ≐ weight K (succ b) b t :=
  (qmul_congr (.eqRefl _) (phase_at_real p b t hb)).eqTrans
    (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K)))

/-- Multiplication by the observed real zeroth-order weight recovers the
original retained Euler summand on the real axis. -/
theorem retained_row_at_real (q o c l K p b t : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (realEulerRow b K l zero t) (sample q o c t) ≐
      eulerTerm q o c l K p (succ b) b zero zero b t := by
  let Z := sample q o c t
  let L := logWeight l t
  let W := weight K (succ b) b t
  have zeroth : Γ ⊢[PRAAx] realEulerRow b K l zero t ≐ qmul L W :=
    qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) (power_zero (logSample l t))).eqTrans
      (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K))))
  exact (qmul_congr zeroth (.eqRefl Z)).eqTrans ((qmul_associative L W Z).eqTrans
    (qmul_congr (.eqRefl _) ((qmul_commutative W Z).eqTrans (qmul_congr (.eqRefl _) (weight_at_real K p b t hb).eqSymm))))

private theorem principal_row_at_real (q c l K p b t : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (realEulerRow b K l zero t) (augmentedSample q c t (count q)) ≐
      qmul (logWeight l t) (unitDirichletRow q K p t (succ b) b zero zero b) := by
  let Z := unitSample q t
  let L := logWeight l t
  let W := weight K (succ b) b t
  have zeroth : Γ ⊢[PRAAx] realEulerRow b K l zero t ≐ qmul L W :=
    qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) (power_zero (logSample l t))).eqTrans
      (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K))))
  have principal : Γ ⊢[PRAAx] augmentedSample q c t (count q) ≐ Z :=
    augmented_sample_principal q c t
  exact (qmul_congr zeroth principal).eqTrans ((qmul_associative L W Z).eqTrans
    (qmul_congr (.eqRefl _) ((qmul_commutative W Z).eqTrans (qmul_congr (.eqRefl _) (weight_at_real K p b t hb).eqSymm))))

def rateDenominator (o : Observation) (x : PTm n) : PTm n := pw (scalarAt o.grid.scale x) (num 3)
def rootPrecision (o : Observation) (x : PTm n) : PTm n := scalarAt o.weightClock x
def logPrecision (o : Observation) (x : PTm n) : PTm n := clock (scalarAt o.logarithmClock x)

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (a : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt a x) = scalarAt a (Syn.subst σ x) := by simp only [scalarAt,Syn.subst_subst]

ipra_subst rateDenominator [subst_scalarAt,pw,subst_ap2,PTm.subst_num]
ipra_subst rootPrecision [subst_scalarAt]
ipra_subst logPrecision [subst_scalarAt,subst_clock]

private theorem observed_zeroth (o : Observation) (x i : PTm n)
    (h : Γ ⊢[PRAAx] scalarAt o.order x ≐ zero) :
    Γ ⊢[PRAAx] inst2 (observedBody o) i x ≐
      realEulerRow (rateDenominator o x) (rootPrecision o x) (logPrecision o x) zero (succ i) := by
  simp only [observedBody,inst2,subst_observedWeight,PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  change Γ ⊢[PRAAx] realEulerRow _ _ _ (scalarAt o.order x) _ ≐ _
  unfold rateDenominator rootPrecision logPrecision
  ipra_congr (realEulerRow (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl _,.eqRefl _,.eqRefl _,h,.eqRefl _] using [subst_realEulerRow]

private def lhsBody (principal : Bool) : PTm 2 := shiftBody (if principal then eulerOrderBody else eulerBody)

private def lhsData (principal : Bool) (q j c l K p b : PTm n) : PTm n :=
  if principal then orderData l zero zero (PrincipalRightVaryingConvolution.data q l K p (succ b) b zero zero b)
  else RetainedVaryingEulerCutoff.data q j c l K p (succ b) b zero zero b

@[simp] private theorem subst_lhsData {m : ℕ} (principal : Bool) (σ : Fin n → PTm m) (q j c l K p b : PTm n) :
    Syn.subst σ (lhsData principal q j c l K p b) = lhsData principal (Syn.subst σ q) (Syn.subst σ j)
      (Syn.subst σ c) (Syn.subst σ l) (Syn.subst σ K) (Syn.subst σ p) (Syn.subst σ b) := by
  cases principal <;> simp only [lhsData,Bool.false_eq_true,if_false,if_true,subst_orderData,
    PrincipalRightVaryingConvolution.subst_data,RetainedVaryingEulerCutoff.subst_data,PTm.subst_succ,PTm.subst_zero]

private theorem column_as_heads (principal : Bool) (o : Observation) (q d c p X x j : PTm n)
    (hj : Γ ⊢[PRAAx] if principal then j ≐ count q else lt j (count q))
    (h : Γ ⊢[PRAAx] scalarAt o.order x ≐ zero) (hb : Γ ⊢[PRAAx] le one (rateDenominator o x)) :
    let b := rateDenominator o x
    let l := logPrecision o x
    let K := rootPrecision o x
    Γ ⊢[PRAAx] column (matrix (observedBody o)) j X (parameters q d c x) ≐
      qsub (sum (lhsBody principal) X (lhsData principal q j c l K p b))
        (eulerHead (q*d) (entry (table q d) j) c l K p (succ b) b zero zero b X) := by
  intro b l K
  let F := lhsBody principal
  let G := shiftBody eulerBody
  let y := lhsData principal q j c l K p b
  let z := RetainedVaryingEulerCutoff.data (q*d) (entry (table q d) j) c l K p (succ b) b zero zero b
  let M := matrix (observedBody o)
  let v := parameters q d c x
  have rows : Γ ⊢[PRAAx] sum (columnBody M) X (pairT j v) ≐ sum (differenceBody F G) X (pairT y z) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
    simp only [F,G,y,z,v,b,l,K,Syn.shift,subst_pairT,subst_parameters,subst_lhsData,subst_rateDenominator,
      subst_logPrecision,subst_rootPrecision,RetainedVaryingEulerCutoff.subst_data,
      LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,PrimeRemainderRealMeanRows.subst_table,
      PTm.subst_succ,PTm.subst_mul,PTm.subst_zero]
    let sh (a : PTm n) := Syn.shift a
    let i : PTm (n+1) := var 0
    let t := succ i
    let Δ := lt i (sh X)::Γ.map Fm.shift
    let b' := rateDenominator o (sh x)
    let l' := logPrecision o (sh x)
    let K' := rootPrecision o (sh x)
    let Z := realEulerRow b' K' l' zero t
    let o' := entry (table (sh q) (sh d)) (sh j)
    let y' := lhsData principal (sh q) (sh j) (sh c) l' K' (sh p) b'
    let z' := RetainedVaryingEulerCutoff.data (sh q*sh d) o' (sh c) l' K' (sh p) (succ b') b' zero zero b'
    have hb' : Δ ⊢[PRAAx] le one b' := by
      simpa only [b',sh,b,Syn.shift,subst_rateDenominator] using (Order.shift_one_le hb).wk
    have hOrder : Δ ⊢[PRAAx] scalarAt o.order (sh x) ≐ zero := by
      simpa only [sh,Syn.shift,Fm.shift,Fm.subst_eq,subst_scalarAt,PTm.subst_zero] using h.shift.wk
    have read : Δ ⊢[PRAAx] inst2 (columnBody M) i (pairT (sh j) (parameters (sh q) (sh d) (sh c) (sh x))) ≐
        qsub (qmul Z (augmentedSample (sh q) (sh c) t (sh j))) (qmul Z (sample (sh q*sh d) o' (sh c) t)) :=
      (column_entry M i (sh j) _).eqTrans ((matrix_at_character_samples (observedBody o) i (sh j) (sh q) (sh d) (sh c) (sh x)).eqTrans
        ((qmul_congr (observed_zeroth o (sh x) i hOrder) (.eqRefl _)).eqTrans (multiplication_difference _ _ _).eqSymm))
    have right : Δ ⊢[PRAAx] qmul Z (sample (sh q*sh d) o' (sh c) t) ≐ inst2 G i z' := by
      rw [inst2_shiftBody]
      exact (retained_row_at_real (sh q*sh d) o' (sh c) l' K' (sh p) b' t hb').eqTrans
        ((euler_body_at (sh q*sh d) o' (sh c) l' K' (sh p) (succ b') b' zero zero b' t).eqSymm)
    have left : Δ ⊢[PRAAx] qmul Z (augmentedSample (sh q) (sh c) t (sh j)) ≐ inst2 F i y' := by
      unfold F lhsBody
      rw [inst2_shiftBody]
      cases principal
      · have hj' : Δ ⊢[PRAAx] lt (sh j) (count (sh q)) := by
          simpa only [sh,Syn.shift,subst_count] using (Order.shift_lt hj).wk
        exact (qmul_congr (.eqRefl Z) (augmented_sample_retained (sh q) (sh c) t (sh j) hj')).eqTrans
          ((retained_row_at_real (sh q) (sh j) (sh c) l' K' (sh p) b' t hb').eqTrans
            (euler_body_at (sh q) (sh j) (sh c) l' K' (sh p) (succ b') b' zero zero b' t).eqSymm)
      · have eq : Γ ⊢[PRAAx] j ≐ count q := hj
        have hj' : Δ ⊢[PRAAx] sh j ≐ count (sh q) := by
          simpa only [sh,Syn.shift,Fm.shift,Fm.subst_eq,subst_count] using eq.shift.wk
        have swap : Δ ⊢[PRAAx] augmentedSample (sh q) (sh c) t (sh j) ≐ augmentedSample (sh q) (sh c) t (count (sh q)) := by
          ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
            with [.eqRefl _,.eqRefl _,.eqRefl _,hj'] using [RetainedCharacterColumnReindex.subst_augmentedSample]
        have powerOne : Δ ⊢[PRAAx] qmul (GaussianRationalReciprocal.power (logSample l' t) zero)
            (qmul (logWeight l' t) (unitDirichletRow (sh q) K' (sh p) t (succ b') b' zero zero b')) ≐
            qmul (logWeight l' t) (unitDirichletRow (sh q) K' (sh p) t (succ b') b' zero zero b') :=
          (qmul_congr (power_zero _) (.eqRefl _)).eqTrans ((qmul_commutative qone _).eqTrans (qmul_one_right _ (qmul_canonical _ _)))
        exact (qmul_congr (.eqRefl Z) swap).eqTrans
          ((principal_row_at_real (sh q) (sh c) l' K' (sh p) b' t hb').eqTrans
            (((weighted_euler_body_at (Γ := Δ) (sh q) l' K' (sh p) (succ b') b' zero zero b' zero zero t).eqTrans powerOne).eqSymm))
    exact read.eqTrans ((qsub_congr left right).eqTrans (difference_body_at F G i y' z').eqSymm)
  exact rows.eqTrans (finite_sum_difference F G X y z)

/-- The retained column of the observed switched matrix is exactly one
original Euler prefix at q minus another at qd. -/
theorem retained_column_readback (o : Observation) (q d c p X x j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (count q)) (h : Γ ⊢[PRAAx] scalarAt o.order x ≐ zero)
    (hb : Γ ⊢[PRAAx] le one (rateDenominator o x)) :
    let b := rateDenominator o x
    let l := logPrecision o x
    let K := rootPrecision o x
    Γ ⊢[PRAAx] column (matrix (observedBody o)) j X (parameters q d c x) ≐
      qsub (eulerHead q j c l K p (succ b) b zero zero b X)
        (eulerHead (q*d) (entry (table q d) j) c l K p (succ b) b zero zero b X) :=
  column_as_heads false o q d c p X x j hj h hb

/-- The last augmented column has the literal principal Euler prefix
and the original retained twist at the larger modulus. -/
theorem principal_column_readback (o : Observation) (q d c p X x : PTm n)
    (h : Γ ⊢[PRAAx] scalarAt o.order x ≐ zero) (hb : Γ ⊢[PRAAx] le one (rateDenominator o x)) :
    let b := rateDenominator o x
    let l := logPrecision o x
    let K := rootPrecision o x
    Γ ⊢[PRAAx] column (matrix (observedBody o)) (count q) X (parameters q d c x) ≐
      qsub (eulerPrefix q l K p (succ b) b zero zero b X zero)
        (eulerHead (q*d) (entry (table q d) (count q)) c l K p (succ b) b zero zero b X) :=
  column_as_heads true o q d c p X x (count q) (.eqRefl _) h hb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMean
