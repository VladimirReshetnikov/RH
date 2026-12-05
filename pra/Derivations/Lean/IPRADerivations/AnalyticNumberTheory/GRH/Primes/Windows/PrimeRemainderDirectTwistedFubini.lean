import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDirectTwistedPrefix
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! Exact exchange of the original positive cutoff and the paired
augmented character list. The twisted cells remain at the product level. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDirectTwistedFubini

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd subst_qmul)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalFiniteSum (sum subst_sum addBody sum_add multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (rowFirst columnFirst rowSumBody rowBody row_entry row_sum_at)
open GaussianRationalMatrixFiniteSums (negativeBody sum_negative)
open GeneratedExponentTables (count subst_count)
open RetainedCharacterColumn (characterColumn columnData)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open RetainedCharacterColumnReindex (sampleBody sample_body_at augmented_sum augmentedSample)
open ChangedLevelCharacterSamples (sample)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderDirectTwistedColumn (twistedBody twistedColumn twisted_at signedColumn normalizedSignedColumn)
open PrimeRemainderDirectTwistedPrefix (activeCutoff directBody directProjection direct_at)
open PrimeRemainderSignedEulerPrefix (observedWeight subst_observedWeight)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderHarmonicBound (SmoothingData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def subBody (f g : PTm 2) : PTm 2 := qsub f g

private theorem sub_body_at (f g : PTm 2) (i y : PTm n) :
    inst2 (subBody f g) i y = qsub (inst2 f i y) (inst2 g i y) := by
  simp only [subBody,inst2,subst_qsub]

private theorem sum_sub (f g : PTm 2) (N z : PTm n) :
    Γ ⊢[PRAAx] sum (subBody f g) N z ≐ qsub (sum f N z) (sum g N z) :=
  (GaussianRationalFiniteSum.sum_add f (negativeBody g) N z).eqTrans (qadd_congr (.eqRefl _) (sum_negative g N z))

private def liftBody (left : Bool) (f : PTm 2) : PTm 2 :=
  inst2 f (var 0) (if left then fstT (var 1) else sndT (var 1))

private theorem lift_at (left : Bool) (f : PTm 2) (i z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftBody left f) i (pairT z y) ≐ inst2 f i (if left then z else y) := by
  cases left
  · have read : inst2 (liftBody false f) i (pairT z y) = inst2 f i (sndT (pairT z y)) := by
      change Syn.subst ![i,pairT z y] (Syn.subst ![var 0,sndT (var 1)] f) = _
      simp only [inst2,Syn.subst_subst]
      congr 1
      funext j
      fin_cases j <;> simp
    exact read ▸ congrInst2 f (.eqRefl i) (snd_pair z y)
  · have read : inst2 (liftBody true f) i (pairT z y) = inst2 f i (fstT (pairT z y)) := by
      change Syn.subst ![i,pairT z y] (Syn.subst ![var 0,fstT (var 1)] f) = _
      simp only [inst2,Syn.subst_subst]
      congr 1
      funext j
      fin_cases j <;> simp
    exact read ▸ congrInst2 f (.eqRefl i) (fst_pair z y)

private theorem lifted_sum (left : Bool) (f : PTm 2) (N z y : PTm n) :
    Γ ⊢[PRAAx] sum (liftBody left f) N (pairT z y) ≐ sum f N (if left then z else y) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  cases left <;> rw [shift_pairT] <;> exact lift_at _ f _ (Syn.shift z) (Syn.shift y)

private def pairedInput (q d p t : PTm n) : PTm n :=
  pairT (RetainedCharacterColumnReindex.data q p t zero) (pairT (pairT q d) (pairT p t))

ipra_subst pairedInput [RetainedCharacterColumnReindex.subst_data,subst_pairT,PTm.subst_zero]

private def pairedBody : PTm 2 := subBody (liftBody true sampleBody) (liftBody false twistedBody)

private theorem paired_total (q d p t : PTm n) :
    Γ ⊢[PRAAx] sum pairedBody (succ (count q)) (pairedInput q d p t) ≐ signedColumn q d p t := by
  let C := succ (count q)
  let L := RetainedCharacterColumnReindex.data q p t zero
  let R := pairT (pairT q d) (pairT p t)
  exact (sum_sub (liftBody true sampleBody) (liftBody false twistedBody) C (pairT L R)).eqTrans
    (GaussianRationalSyntheticDivision.qsub_congr
      ((lifted_sum true sampleBody C L R).eqTrans (augmented_sum q p t zero))
      (lifted_sum false twistedBody C L R))

def parameters (q d p x : PTm n) : PTm n := pairT (pairT q d) (pairT p x)

ipra_subst parameters [subst_pairT]

private def pairedSample (q d p t a : PTm n) : PTm n := inst2 pairedBody a (pairedInput q d p t)

ipra_subst pairedSample [subst_inst2,subst_pairedInput]

def matrix (w : PTm 2) : PTm 3 :=
  let z := var 2
  let u := fstT z
  let v := sndT z
  qmul (inst2 w (var 0) (sndT v)) (pairedSample (fstT u) (sndT u) (fstT v) (succ (var 0)) (var 1))

theorem matrix_at (w : PTm 2) (i a q d p x : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix w) i a (parameters q d p x) ≐
      qmul (inst2 w i x) (pairedSample q d p (succ i) a) := by
  let z := parameters q d p x
  have l : Γ ⊢[PRAAx] fstT z ≐ pairT q d := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT z ≐ pairT p x := snd_pair _ _
  have read : Γ ⊢[PRAAx] pairedSample (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (succ i) a ≐
      pairedSample q d p (succ i) a := by
    ipra_congr (pairedSample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [(congrFst l).eqTrans (fst_pair _ _),(congrSnd l).eqTrans (snd_pair _ _),
        (congrFst r).eqTrans (fst_pair _ _),.eqRefl _,.eqRefl _] using [subst_pairedSample]
  simpa only [matrix,inst3,subst_qmul,subst_inst2,subst_pairedSample,subst_fstT,subst_sndT,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,z] using
    qmul_congr (congrInst2 w (.eqRefl i) ((congrSnd r).eqTrans (snd_pair p x))) read

/-- Read the switched matrix at the original augmented ordinal and
at its stored twist ordinal, including the last principal row. -/
theorem matrix_at_character_samples (w : PTm 2) (i a q d p x : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix w) i a (parameters q d p x) ≐
      qmul (inst2 w i x) (qsub (augmentedSample q p (succ i) a)
        (sample (q*d) (entry (table q d) a) p (succ i))) :=
  (matrix_at w i a q d p x).eqTrans (qmul_congr (.eqRefl _) (by
    let t := succ i
    let L := RetainedCharacterColumnReindex.data q p t zero
    let R := pairT (pairT q d) (pairT p t)
    change Γ ⊢[PRAAx] inst2 (subBody (liftBody true sampleBody) (liftBody false twistedBody)) a (pairT L R) ≐ _
    rw [sub_body_at]
    exact GaussianRationalSyntheticDivision.qsub_congr
      ((lift_at true sampleBody a L R).eqTrans (sample_body_at q p t zero a))
      ((lift_at false twistedBody a L R).eqTrans (twisted_at q d p t a))))

private theorem subst_characterColumn {m : ℕ} (σ : Fin n → PTm m) (q p t : PTm n) :
    Syn.subst σ (characterColumn q p t) = characterColumn (Syn.subst σ q) (Syn.subst σ p) (Syn.subst σ t) := by
  simp only [characterColumn,columnData,GaussianRationalHorner.subst_qadd,subst_naturalPoint,
    subst_eqb,subst_ex2,subst_sum,subst_count,subst_pairT,PTm.subst_succ,PTm.subst_zero]

private theorem subst_signedColumn {m : ℕ} (σ : Fin n → PTm m) (q d p t : PTm n) :
    Syn.subst σ (signedColumn q d p t) =
      signedColumn (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ p) (Syn.subst σ t) := by
  change Syn.subst σ (qsub (characterColumn q p t)
    (sum twistedBody (succ (count q)) (pairT (pairT q d) (pairT p t)))) = _
  simp only [subst_qsub,subst_characterColumn,subst_sum,subst_count,subst_pairT,PTm.subst_succ]
  rfl

def weightedBody (w : PTm 2) : PTm 2 :=
  let z := var 1
  let u := fstT z
  let v := sndT z
  qmul (inst2 w (var 0) (sndT v)) (signedColumn (fstT u) (sndT u) (fstT v) (succ (var 0)))

private theorem weighted_at (w : PTm 2) (q d p x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody w) i (parameters q d p x) ≐
      qmul (inst2 w i x) (signedColumn q d p (succ i)) := by
  let z := parameters q d p x
  have l : Γ ⊢[PRAAx] fstT z ≐ pairT q d := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT z ≐ pairT p x := snd_pair _ _
  have read : Γ ⊢[PRAAx] signedColumn (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (succ i) ≐
      signedColumn q d p (succ i) := by
    ipra_congr (signedColumn (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [(congrFst l).eqTrans (fst_pair _ _),(congrSnd l).eqTrans (snd_pair _ _),
        (congrFst r).eqTrans (fst_pair _ _),.eqRefl _] using [subst_signedColumn]
  have e : Syn.subst ![i,z] (Syn.subst ![var 0,sndT (sndT (var 1))] w) = inst2 w i (sndT (sndT z)) := by
    simp only [inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  change Γ ⊢[PRAAx] Syn.subst ![i,z] (weightedBody w) ≐ _
  simp only [weightedBody,inst2,subst_qmul,subst_signedColumn,subst_fstT,subst_sndT,
    PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,e]
  exact qmul_congr (congrInst2 w (.eqRefl i) ((congrSnd r).eqTrans (snd_pair p x))) read

private theorem row_total (w : PTm 2) (q d p x i : PTm n) :
    let C := succ (count q)
    let z := parameters q d p x
    Γ ⊢[PRAAx] inst2 (rowSumBody (matrix w)) i (pairT C z) ≐ inst2 (weightedBody w) i z := by
  intro C z
  let f := matrix w
  let v := inst2 w i x
  let y := pairedInput q d p (succ i)
  have compare : Γ ⊢[PRAAx] sum (rowBody f) C (pairT i z) ≐ sum (multiplyBody pairedBody) C (pairT v y) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ C _ _ (.allI (.impI ?_))
    let sh (t : PTm n) := Syn.shift t
    let a : PTm (n+1) := var 0
    let Δ := lt a (sh C)::Γ.map Fm.shift
    let z' := parameters (sh q) (sh d) (sh p) (sh x)
    let y' := pairedInput (sh q) (sh d) (sh p) (succ (sh i))
    let v' := inst2 w (sh i) (sh x)
    have left := (row_entry (Γ := Δ) f (sh i) a z').eqTrans (matrix_at w (sh i) a (sh q) (sh d) (sh p) (sh x))
    have right : Δ ⊢[PRAAx] inst2 (multiplyBody pairedBody) a (pairT v' y') ≐ qmul v' (inst2 pairedBody a y') :=
      multiply_body_at pairedBody v' a y'
    simpa only [Δ,a,z',y',v',z,y,v,sh,Syn.shift,subst_pairT,subst_parameters,subst_inst2,
      subst_pairedInput,PTm.subst_succ] using left.eqTrans right.eqSymm
  exact (row_sum_at f i C z).eqTrans (compare.eqTrans ((sum_multiply pairedBody v C y).eqTrans
    ((qmul_congr (.eqRefl _) (paired_total q d p (succ i))).eqTrans (weighted_at w q d p x i).eqSymm)))

/-- Interchange the exact finite signed cutoff sums. Each character
column retains its paired root samples from the two original moduli. -/
theorem character_first_eq (w : PTm 2) (q d p X x : PTm n) :
    Γ ⊢[PRAAx] columnFirst (matrix w) X (succ (count q)) (parameters q d p x) ≐
      sum (weightedBody w) X (parameters q d p x) := by
  let f := matrix w
  let C := succ (count q)
  let z := parameters q d p x
  have rows : Γ ⊢[PRAAx] rowFirst f X C z ≐ sum (weightedBody w) X z := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift X)::Γ.map Fm.shift
    have e := row_total (Γ := Δ) w (Syn.shift q) (Syn.shift d) (Syn.shift p) (Syn.shift x) i
    simpa only [Δ,i,z,C,f,Syn.shift,subst_pairT,subst_parameters,subst_count,PTm.subst_succ] using e
  exact (GaussianRationalFubini.fubini f X C z).eqSymm.eqTrans rows

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (a : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt a x) = scalarAt a (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

/-- Weights of the actual original window, entered at the positive
integer corresponding to each prefix index. -/
def observedBody (data : Observation) : PTm 2 := observedWeight data (succ (var 0)) (var 1)

private theorem observed_at (data : Observation) (i x : PTm n) :
    inst2 (observedBody data) i x = observedWeight data (succ i) x := by
  simp only [observedBody,inst2,subst_observedWeight,PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The direct projection previously compared with the original
normalized sample is exactly one divided character-first sum. Both
summation ranges and the original phase clock are unchanged. -/
theorem normalized_character_first (data : Observation) (smoothing : SmoothingData) (x p : PTm n) :
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    let X := activeCutoff data x
    let C := succ (count q)
    Γ ⊢[PRAAx] directProjection data smoothing x p ≐
      qmul (radiusPoint one C) (columnFirst (matrix (observedBody data)) X C (parameters q d p x)) := by
  intro q d X C
  let W := observedBody data
  let z := parameters q d p x
  let f := directBody data smoothing
  let g := weightedBody W
  let R := radiusPoint one C
  have sums : Γ ⊢[PRAAx] sum f X (pairT p x) ≐ sum (multiplyBody g) X (pairT R z) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
    let sh (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let y := sh x
    let p' := sh p
    let q' := scalarAt smoothing.modulus y
    let d' := scalarAt smoothing.twist y
    let z' := parameters q' d' p' y
    let R' := radiusPoint one (succ (count q'))
    let E := observedWeight data (succ i) y
    let S := signedColumn q' d' p' (succ i)
    let Δ := lt i (sh X)::Γ.map Fm.shift
    have left : Δ ⊢[PRAAx] inst2 f i (pairT p' y) ≐ qmul E (qmul R' S) :=
      direct_at data smoothing i y p'
    have right : Δ ⊢[PRAAx] inst2 (multiplyBody g) i (pairT R' z') ≐ qmul R' (qmul E S) := by
      refine (multiply_body_at g R' i z').eqTrans (qmul_congr (.eqRefl _) ?_)
      simpa only [W,observed_at] using (weighted_at (Γ := Δ) (observedBody data) q' d' p' y i)
    have commute : Δ ⊢[PRAAx] qmul E (qmul R' S) ≐ qmul R' (qmul E S) :=
      (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans
        (qmul_associative _ _ _))
    have row := left.eqTrans (commute.eqTrans right.eqSymm)
    simpa only [Δ,i,y,p',q',d',z',R',R,z,q,d,C,sh,Syn.shift,subst_pairT,subst_parameters,subst_radiusPoint,
      subst_count,subst_scalarAt,one,PTm.subst_succ,PTm.subst_zero] using row
  exact sums.eqTrans ((sum_multiply g R X z).eqTrans
    (qmul_congr (.eqRefl _) (character_first_eq W q d p X x).eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDirectTwistedFubini
