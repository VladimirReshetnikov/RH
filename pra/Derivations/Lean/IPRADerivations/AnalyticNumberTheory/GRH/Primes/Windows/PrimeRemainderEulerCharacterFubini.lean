import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerWeightReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnReindex
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-! Swap the positive cutoff and the original augmented character
column without changing either the sampled weights or the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerCharacterFubini

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (rowFirst columnFirst rowSumBody rowBody row_sum_at row_entry column_entry)
open RetainedCharacterColumn (characterColumn columnData)
open RetainedCharacterColumnReindex (augmentedSample subst_augmentedSample sampleBody sample_body_at augmented_sum
  augmented_sample_retained)
open GeneratedExponentTables (count subst_count)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open PrimeRemainderEulerWeightReadback (realEulerRow subst_realEulerRow with_character_at_real)
open RetainedVaryingEulerLogCutoff (orderData subst_orderData eulerOrderBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def parameters (q p x : PTm n) : PTm n := pairT (pairT q p) x

ipra_subst parameters [subst_pairT]

private theorem subst_characterColumn {m : ℕ} (σ : Fin n → PTm m) (q p t : PTm n) :
    Syn.subst σ (characterColumn q p t) =
      characterColumn (Syn.subst σ q) (Syn.subst σ p) (Syn.subst σ t) := by
  simp only [characterColumn,columnData,subst_qadd,subst_naturalPoint,subst_eqb,subst_ex2,subst_sum,
    subst_count,subst_pairT,PTm.subst_succ,PTm.subst_zero]

/-- The positive integer index is i+1, and each cell uses the original
augmented character sample. -/
def matrix (w : PTm 2) : PTm 3 :=
  let z := var 2
  qmul (inst2 w (var 0) (sndT z))
    (augmentedSample (fstT (fstT z)) (sndT (fstT z)) (succ (var 0)) (var 1))

theorem matrix_at (w : PTm 2) (i a q p x : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix w) i a (parameters q p x) ≐
      qmul (inst2 w i x) (augmentedSample q p (succ i) a) := by
  let z := parameters q p x
  have pair : Γ ⊢[PRAAx] fstT z ≐ pairT q p := fst_pair _ _
  have read : Γ ⊢[PRAAx] augmentedSample (fstT (fstT z)) (sndT (fstT z)) (succ i) a ≐
      augmentedSample q p (succ i) a := by
    ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [(congrFst pair).eqTrans (fst_pair _ _),(congrSnd pair).eqTrans (snd_pair _ _),.eqRefl _, .eqRefl _]
      using [subst_augmentedSample]
  simpa only [matrix,inst3,subst_qmul,subst_inst2,subst_augmentedSample,subst_fstT,subst_sndT,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,z,parameters] using
    qmul_congr (congrInst2 w (.eqRefl i) (snd_pair (pairT q p) x)) read

/-- The prime-power-first row after summing the original augmented
character samples. -/
def weightedColumnBody (w : PTm 2) : PTm 2 :=
  let z := var 1
  qmul (inst2 w (var 0) (sndT z)) (characterColumn (fstT (fstT z)) (sndT (fstT z)) (succ (var 0)))

theorem weighted_column_at (w : PTm 2) (i q p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedColumnBody w) i (parameters q p x) ≐
      qmul (inst2 w i x) (characterColumn q p (succ i)) := by
  let z := parameters q p x
  have pair : Γ ⊢[PRAAx] fstT z ≐ pairT q p := fst_pair _ _
  have read : Γ ⊢[PRAAx] characterColumn (fstT (fstT z)) (sndT (fstT z)) (succ i) ≐
      characterColumn q p (succ i) := by
    ipra_congr (characterColumn (var 0) (var 1) (var 2) : PTm 3)
      with [(congrFst pair).eqTrans (fst_pair _ _),(congrSnd pair).eqTrans (snd_pair _ _),.eqRefl _]
      using [subst_characterColumn]
  have e : Syn.subst ![i,z] (Syn.subst ![var 0,sndT (var 1)] w) = inst2 w i (sndT z) := by
    simp only [inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  change Γ ⊢[PRAAx] Syn.subst ![i,z] (weightedColumnBody w) ≐ _
  simp only [weightedColumnBody,inst2,subst_qmul,subst_characterColumn,subst_fstT,subst_sndT,
    PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,e]
  exact qmul_congr (congrInst2 w (.eqRefl i) (snd_pair (pairT q p) x)) read

private theorem row_total (w : PTm 2) (q p x i : PTm n) :
    let C := succ (count q)
    let z := parameters q p x
    Γ ⊢[PRAAx] inst2 (rowSumBody (matrix w)) i (pairT C z) ≐ inst2 (weightedColumnBody w) i z := by
  intro C z
  let f := matrix w
  let v := inst2 w i x
  let y := RetainedCharacterColumnReindex.data q p (succ i) zero
  have compare : Γ ⊢[PRAAx] sum (rowBody f) C (pairT i z) ≐ sum (multiplyBody sampleBody) C (pairT v y) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ C _ _ (.allI (.impI ?_))
    let sh (t : PTm n) := Syn.shift t
    let a : PTm (n+1) := var 0
    let Δ := lt a (sh C)::Γ.map Fm.shift
    let z' := parameters (sh q) (sh p) (sh x)
    let y' := RetainedCharacterColumnReindex.data (sh q) (sh p) (succ (sh i)) zero
    let v' := inst2 w (sh i) (sh x)
    have left := (row_entry (Γ := Δ) f (sh i) a z').eqTrans (matrix_at w (sh i) a (sh q) (sh p) (sh x))
    have right := (multiply_body_at (Γ := Δ) sampleBody v' a y').eqTrans
      (qmul_congr (.eqRefl v') (sample_body_at (sh q) (sh p) (succ (sh i)) zero a))
    simpa only [Δ,a,z',y',v',z,y,v,sh,Syn.shift,subst_pairT,subst_parameters,subst_inst2,
      RetainedCharacterColumnReindex.subst_data,PTm.subst_succ,PTm.subst_zero] using left.eqTrans right.eqSymm
  exact (row_sum_at f i C z).eqTrans (compare.eqTrans ((sum_multiply sampleBody v C y).eqTrans
    ((qmul_congr (.eqRefl _) (augmented_sum q p (succ i) zero)).eqTrans (weighted_column_at w i q p x).eqSymm)))

/-- Exact exchange of the two finite sums, for any actual cutoff
weights. The character-first order keeps the added principal slot. -/
theorem character_first_eq (w : PTm 2) (q p X x : PTm n) :
    Γ ⊢[PRAAx] columnFirst (matrix w) X (succ (count q)) (parameters q p x) ≐
      sum (weightedColumnBody w) X (parameters q p x) := by
  let f := matrix w
  let C := succ (count q)
  let z := parameters q p x
  have rows : Γ ⊢[PRAAx] rowFirst f X C z ≐ sum (weightedColumnBody w) X z := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift X)::Γ.map Fm.shift
    have e := row_total (Γ := Δ) w (Syn.shift q) (Syn.shift p) (Syn.shift x) i
    simpa only [Δ,i,z,C,f,Syn.shift,subst_pairT,subst_parameters,subst_count,PTm.subst_succ] using e
  exact (GaussianRationalFubini.fubini f X C z).eqSymm.eqTrans rows

/-- Parameters of the original strict-right Euler row. -/
def eulerParameters (E K l k : PTm n) : PTm n := pairT (pairT E K) (pairT l k)

ipra_subst eulerParameters [subst_pairT]

def eulerWeightBody : PTm 2 :=
  let z := var 1
  realEulerRow (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (sndT (sndT z)) (succ (var 0))

private theorem euler_weight_at (i E K l k : PTm n) :
    Γ ⊢[PRAAx] inst2 eulerWeightBody i (eulerParameters E K l k) ≐ realEulerRow E K l k (succ i) := by
  let z := eulerParameters E K l k
  have left : Γ ⊢[PRAAx] fstT z ≐ pairT E K := fst_pair _ _
  have right : Γ ⊢[PRAAx] sndT z ≐ pairT l k := snd_pair _ _
  simp only [eulerWeightBody,inst2,subst_realEulerRow,subst_fstT,subst_sndT,
    PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (realEulerRow (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst left).eqTrans (fst_pair _ _),(congrSnd left).eqTrans (snd_pair _ _),
      (congrFst right).eqTrans (fst_pair _ _),(congrSnd right).eqTrans (snd_pair _ _),.eqRefl _]
    using [subst_realEulerRow]

/-- Each retained character's column-first prefix is the checked
finite Euler moment at the matching actual strict-right mesh. -/
theorem retained_moment_column (q p a E K l k X : PTm n) (ha : Γ ⊢[PRAAx] lt a (count q)) :
    let w := eulerWeightBody
    let z := parameters q p (eulerParameters E K l k)
    let y := orderData l k zero (RetainedVaryingEulerCutoff.data q a p l K zero (succ E) E zero zero one)
    Γ ⊢[PRAAx] GaussianRationalFubini.column (matrix w) a X z ≐
      sum (shiftBody eulerOrderBody) X y := by
  intro w z y
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X)::Γ.map Fm.shift
  let z' := parameters (sh q) (sh p) (eulerParameters (sh E) (sh K) (sh l) (sh k))
  let y' := orderData (sh l) (sh k) zero
    (RetainedVaryingEulerCutoff.data (sh q) (sh a) (sh p) (sh l) (sh K) zero (succ (sh E)) (sh E) zero zero one)
  have aLive : Δ ⊢[PRAAx] lt (sh a) (count (sh q)) := by
    simpa only [Δ,sh,Syn.shift,subst_count] using (Order.shift_lt ha).wk
  have first := (column_entry (Γ := Δ) (matrix w) i (sh a) z').eqTrans
    (matrix_at w i (sh a) (sh q) (sh p) (eulerParameters (sh E) (sh K) (sh l) (sh k)))
  have middle := qmul_congr (euler_weight_at i (sh E) (sh K) (sh l) (sh k))
    (augmented_sample_retained (sh q) (sh p) (succ i) (sh a) aLive)
  have euler := with_character_at_real (Γ := Δ) (sh q) (sh a) (sh p) (sh E) (sh K) zero (sh l) (sh k) (succ i)
  have final := first.eqTrans (middle.eqTrans ((qmul_commutative _ _).eqTrans euler))
  have yEq : Syn.shift y = y' := by
    simp only [y,y',sh,Syn.shift,subst_orderData,RetainedVaryingEulerCutoff.subst_data,one,PTm.subst_succ,PTm.subst_zero]
  rw [shift_pairT,yEq,inst2_shiftBody]
  simpa only [i,Δ,z,z',y',sh,Syn.shift,subst_parameters,subst_eulerParameters] using final

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerCharacterFubini
