import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderVariableFiniteEuler

/-! The finite switched character average at the original complex
strict-right weight, including the principal and retained columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderComplexFiniteEuler

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open GaussianRationalHorner (qmul qmul_canonical subst_qmul)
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
open ComplexQuarticVariation (weightedPhase subst_weightedPhase)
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original Euler coefficient before the paired character sample. -/
def entryWeight (l K p a b u v den t : PTm n) : PTm n :=
  qmul (logWeight l t) (weightedPhase K p a b u v den t)
ipra_subst entryWeight [subst_qmul,subst_logWeight,subst_weightedPhase]

def weightData (l K p a b u v den : PTm n) : PTm n := pack ![l,K,p,a,b,u,v,den]
ipra_subst weightData [subst_pack]

private def field (i : Fin 8) (x : PTm n) : PTm n := at1 (projections 8 i) x
@[simp] private theorem subst_field {m : ℕ} (i : Fin 8) (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (field i x) = field i (Syn.subst σ x) := at1_subst _ _ _

def weightBody : PTm 2 :=
  let x := var 1
  entryWeight (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x) (field 7 x) (succ (var 0))

theorem weight_at (l K p a b u v den i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (weightData l K p a b u v den) ≐ entryWeight l K p a b u v den (succ i) := by
  let x := weightData l K p a b u v den
  let vals : Fin 8 → PTm n := ![l,K,p,a,b,u,v,den]
  have get (j : Fin 8) : Γ ⊢[PRAAx] field j x ≐ vals j := projections_pack vals j
  simp only [inst2,weightBody,subst_entryWeight,subst_field,PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have read : Γ ⊢[PRAAx] entryWeight (field 0 x) (field 1 x) (field 2 x) (field 3 x)
      (field 4 x) (field 5 x) (field 6 x) (field 7 x) (succ i) ≐
      entryWeight (vals 0) (vals 1) (vals 2) (vals 3) (vals 4) (vals 5) (vals 6) (vals 7) (succ i) := by
    ipra_congr (entryWeight (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,.eqRefl _] using [subst_entryWeight]
  simpa [x,vals] using read

def observedMean (q d c l K p a b u v den X : PTm n) : PTm n :=
  qmul (meanFactor q) (sum (weightedBody weightBody) X (parameters q d c (weightData l K p a b u v den)))

theorem observed_entry_at (q d c l K p a b u v den i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody weightBody) i (parameters q d c (weightData l K p a b u v den)) ≐
      qmul (entryWeight l K p a b u v den (succ i)) (signedColumn q d c (succ i)) :=
  (weighted_at weightBody q d c (weightData l K p a b u v den) i).eqTrans
    (qmul_congr (weight_at l K p a b u v den i) (.eqRefl _))

theorem observed_mean_character_first (q d c l K p a b u v den X : PTm n) :
    Γ ⊢[PRAAx] observedMean q d c l K p a b u v den X ≐
      qmul (meanFactor q) (columnFirst (matrix weightBody) X (succ (count q))
        (parameters q d c (weightData l K p a b u v den))) :=
  qmul_congr (.eqRefl _) (character_first_eq weightBody q d c X _).eqSymm

theorem retained_row (q o c l K p a b u v den t : PTm n) :
    Γ ⊢[PRAAx] qmul (entryWeight l K p a b u v den t) (sample q o c t) ≐
      eulerTerm q o c l K p a b u v den t :=
  (qmul_associative (logWeight l t) (weightedPhase K p a b u v den t) (sample q o c t)).eqTrans
    (qmul_congr (.eqRefl _) (qmul_commutative _ _))

private theorem principal_row (q c l K p a b u v den t : PTm n) :
    Γ ⊢[PRAAx] qmul (entryWeight l K p a b u v den t) (augmentedSample q c t (count q)) ≐
      qmul (logWeight l t) (unitDirichletRow q K p t a b u v den) :=
  (qmul_congr (.eqRefl _) (augmented_sample_principal q c t)).eqTrans
    ((qmul_associative (logWeight l t) (weightedPhase K p a b u v den t) (unitSample q t)).eqTrans
      (qmul_congr (.eqRefl _) (qmul_commutative _ _)))

private def lhsBody (principal : Bool) : PTm 2 := shiftBody (if principal then eulerOrderBody else eulerBody)

private def lhsData (principal : Bool) (q j c l K p a b u v den : PTm n) : PTm n :=
  if principal then orderData l zero zero (PrincipalRightVaryingConvolution.data q l K p a b u v den)
  else RetainedVaryingEulerCutoff.data q j c l K p a b u v den

@[simp] private theorem subst_lhsData {m : ℕ} (principal : Bool) (σ : Fin n → PTm m) (q j c l K p a b u v den : PTm n) :
    Syn.subst σ (lhsData principal q j c l K p a b u v den) = lhsData principal (Syn.subst σ q) (Syn.subst σ j)
      (Syn.subst σ c) (Syn.subst σ l) (Syn.subst σ K) (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ b)
      (Syn.subst σ u) (Syn.subst σ v) (Syn.subst σ den) := by
  cases principal <;> simp only [lhsData,Bool.false_eq_true,if_false,if_true,subst_orderData,
    PrincipalRightVaryingConvolution.subst_data,RetainedVaryingEulerCutoff.subst_data,PTm.subst_zero]

private theorem column_as_heads (principal : Bool) (q d c l K p a b u v den X j : PTm n)
    (hj : Γ ⊢[PRAAx] if principal then j ≐ count q else lt j (count q)) :
    let x := weightData l K p a b u v den
    Γ ⊢[PRAAx] column (matrix weightBody) j X (parameters q d c x) ≐
      qsub (sum (lhsBody principal) X (lhsData principal q j c l K p a b u v den))
        (eulerHead (q*d) (entry (table q d) j) c l K p a b u v den X) := by
  intro x
  let F := lhsBody principal
  let G := shiftBody eulerBody
  let y := lhsData principal q j c l K p a b u v den
  let z := RetainedVaryingEulerCutoff.data (q*d) (entry (table q d) j) c l K p a b u v den
  let M := matrix weightBody
  let arg := parameters q d c x
  have rows : Γ ⊢[PRAAx] sum (columnBody M) X (pairT j arg) ≐ sum (differenceBody F G) X (pairT y z) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
    simp only [F,G,y,z,arg,x,Syn.shift,subst_pairT,subst_parameters,subst_lhsData,subst_weightData,
      RetainedVaryingEulerCutoff.subst_data,LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
      PrimeRemainderRealMeanRows.subst_table,PTm.subst_mul]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let t := succ i
    let Δ := lt i (sh X)::Γ.map Fm.shift
    let a' := sh a
    let b' := sh b
    let l' := sh l
    let K' := sh K
    let u' := sh u
    let v' := sh v
    let d' := sh den
    let x' := weightData l' K' (sh p) a' b' u' v' d'
    let Z := entryWeight l' K' (sh p) a' b' u' v' d' t
    let o' := entry (table (sh q) (sh d)) (sh j)
    let y' := lhsData principal (sh q) (sh j) (sh c) l' K' (sh p) a' b' u' v' d'
    let z' := RetainedVaryingEulerCutoff.data (sh q*sh d) o' (sh c) l' K' (sh p) a' b' u' v' d'
    have read : Δ ⊢[PRAAx] inst2 (columnBody M) i (pairT (sh j) (parameters (sh q) (sh d) (sh c) x')) ≐
        qsub (qmul Z (augmentedSample (sh q) (sh c) t (sh j))) (qmul Z (sample (sh q*sh d) o' (sh c) t)) :=
      (column_entry M i (sh j) _).eqTrans ((matrix_at_character_samples weightBody i (sh j) (sh q) (sh d) (sh c) x').eqTrans
        ((qmul_congr (weight_at l' K' (sh p) a' b' u' v' d' i) (.eqRefl _)).eqTrans (multiplication_difference _ _ _).eqSymm))
    have right : Δ ⊢[PRAAx] qmul Z (sample (sh q*sh d) o' (sh c) t) ≐ inst2 G i z' := by
      rw [inst2_shiftBody]
      exact (retained_row (sh q*sh d) o' (sh c) l' K' (sh p) a' b' u' v' d' t).eqTrans
        ((euler_body_at (sh q*sh d) o' (sh c) l' K' (sh p) a' b' u' v' d' t).eqSymm)
    have left : Δ ⊢[PRAAx] qmul Z (augmentedSample (sh q) (sh c) t (sh j)) ≐ inst2 F i y' := by
      unfold F lhsBody
      rw [inst2_shiftBody]
      cases principal
      · have hj' : Δ ⊢[PRAAx] lt (sh j) (count (sh q)) := by
          simpa only [sh,Syn.shift,subst_count] using (Order.shift_lt hj).wk
        exact (qmul_congr (.eqRefl Z) (augmented_sample_retained (sh q) (sh c) t (sh j) hj')).eqTrans
          ((retained_row (sh q) (sh j) (sh c) l' K' (sh p) a' b' u' v' d' t).eqTrans
            (euler_body_at (sh q) (sh j) (sh c) l' K' (sh p) a' b' u' v' d' t).eqSymm)
      · have eq : Γ ⊢[PRAAx] j ≐ count q := hj
        have hj' : Δ ⊢[PRAAx] sh j ≐ count (sh q) := by
          simpa only [sh,Syn.shift,Fm.shift,Fm.subst_eq,subst_count] using eq.shift.wk
        have swap : Δ ⊢[PRAAx] augmentedSample (sh q) (sh c) t (sh j) ≐ augmentedSample (sh q) (sh c) t (count (sh q)) := by
          ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
            with [.eqRefl _,.eqRefl _,.eqRefl _,hj'] using [RetainedCharacterColumnReindex.subst_augmentedSample]
        have powerOne : Δ ⊢[PRAAx] qmul (GaussianRationalReciprocal.power (logSample l' t) zero)
            (qmul (logWeight l' t) (unitDirichletRow (sh q) K' (sh p) t a' b' u' v' d')) ≐
            qmul (logWeight l' t) (unitDirichletRow (sh q) K' (sh p) t a' b' u' v' d') :=
          (qmul_congr (power_zero _) (.eqRefl _)).eqTrans ((qmul_commutative qone _).eqTrans (qmul_one_right _ (qmul_canonical _ _)))
        exact (qmul_congr (.eqRefl Z) swap).eqTrans
          ((principal_row (sh q) (sh c) l' K' (sh p) a' b' u' v' d' t).eqTrans
            (((weighted_euler_body_at (Γ := Δ) (sh q) l' K' (sh p) a' b' u' v' d' zero zero t).eqTrans powerOne).eqSymm))
    exact read.eqTrans ((qsub_congr left right).eqTrans (difference_body_at F G i y' z').eqSymm)
  exact rows.eqTrans (finite_sum_difference F G X y z)

/-- The retained column has the original Euler prefixes for its paired moduli. -/
theorem retained_column_readback (q d c l K p a b u v den X j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (count q)) :
    Γ ⊢[PRAAx] column (matrix weightBody) j X (parameters q d c (weightData l K p a b u v den)) ≐
      qsub (eulerHead q j c l K p a b u v den X)
        (eulerHead (q*d) (entry (table q d) j) c l K p a b u v den X) :=
  column_as_heads false q d c l K p a b u v den X j hj

/-- The last augmented column pairs the principal prefix with the original retained twist. -/
theorem principal_column_readback (q d c l K p a b u v den X : PTm n) :
    Γ ⊢[PRAAx] column (matrix weightBody) (count q) X (parameters q d c (weightData l K p a b u v den)) ≐
      qsub (eulerPrefix q l K p a b u v den X zero)
        (eulerHead (q*d) (entry (table q d) (count q)) c l K p a b u v den X) :=
  column_as_heads true q d c l K p a b u v den X (count q) (.eqRefl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderComplexFiniteEuler
