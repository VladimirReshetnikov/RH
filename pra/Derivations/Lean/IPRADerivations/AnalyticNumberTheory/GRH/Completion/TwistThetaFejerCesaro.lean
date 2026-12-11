import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerPairAssembly
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFlatMatrixSum

/-! Group the literal Fejér mode pairs as the Cesàro mean of
successive bilateral Fourier prefixes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCesaro

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum sum_succ sum_zero)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open GaussianRationalFlatMatrixSum (flatBody flatSum flat_body_at flat_eq_row_first)
open GaussianRationalFubini (rowBody columnBody row_entry column_entry row column row_succ
  rowFirst columnFirst row_first_succ column_first_succ row_first_zero_rows fubini)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open TwistThetaFejerPairAssembly (magnitude modelData subst_modelData modelBody model_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def difference (i j : PTm n) : PTm n := monus i j+monus j i
ipra_subst difference

def matrix (f : PTm 2) : PTm 3 := inst2 f (difference (var 0) (var 1)) (var 2)

def bilateral (f : PTm 2) (j z : PTm n) : PTm n :=
  qadd (inst2 f zero z) (qadd (sum (shiftBody f) j z) (sum (shiftBody f) j z))
ipra_subst bilateral

def prefixBody (f : PTm 2) : PTm 2 := bilateral f (var 0) (var 1)

theorem bilateral_at (f : PTm 2) (j z : PTm n) :
    inst2 (prefixBody f) j z = bilateral f j z := by
  simp only [prefixBody, inst2, subst_bilateral, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem matrix_at (f : PTm 2) (i j z : PTm n) :
    inst3 (matrix f) i j z = inst2 f (difference i j) z := by
  simp only [matrix, inst3, subst_inst2, subst_difference, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private theorem upper_difference (i j : PTm n) (small : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] difference i j ≐ monus i j :=
  (congrAdd (.eqRefl _) small).eqTrans (add_zero _)

private theorem lower_difference (i j : PTm n) (small : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] difference i j ≐ monus j i :=
  (congrAdd small (.eqRefl _)).eqTrans (zero_add _)

private theorem row_to_prefix (f : PTm 2) (j z : PTm n) :
    Γ ⊢[PRAAx] row (matrix f) j j z ≐ sum (shiftBody f) j z := by
  let g := shiftBody f
  refine (?_ : Γ ⊢[PRAAx] row (matrix f) j j z ≐
    sum (reverseBody g) j (GaussianRationalFiniteSumReversal.data j z)).eqTrans (sum_reverse g j z)
  unfold row
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hi] using [Syn.shift, subst_pairT, GaussianRationalFiniteSumReversal.subst_data]
  let k := Syn.shift j
  let x := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i k :: Γ.map Fm.shift
  have left := congrInst3 (Γ := Δ) (matrix f) (fst_pair k x) (.eqRefl i) (snd_pair k x)
  have right : Δ ⊢[PRAAx] inst2 (reverseBody g) i (GaussianRationalFiniteSumReversal.data k x) ≐
      inst2 f (succ (monus k (succ i))) x := by
    simpa only [g, inst2_shiftBody] using reverse_body_at (Γ := Δ) g i k x
  have index := (upper_difference k i (le_of_lt hi)).eqTrans (Common.monus_succ_of_lt hi)
  simpa only [Δ, k, x, i, Syn.shift] using left.eqTrans (by
    rw [matrix_at]
    exact (congrInst2 f index (.eqRefl x)).eqTrans right.eqSymm)

private theorem column_to_prefix (f : PTm 2) (j z : PTm n) :
    Γ ⊢[PRAAx] column (matrix f) j j z ≐ sum (shiftBody f) j z := by
  let g := shiftBody f
  refine (?_ : Γ ⊢[PRAAx] column (matrix f) j j z ≐
    sum (reverseBody g) j (GaussianRationalFiniteSumReversal.data j z)).eqTrans (sum_reverse g j z)
  unfold column
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hi] using [Syn.shift, subst_pairT, GaussianRationalFiniteSumReversal.subst_data]
  let k := Syn.shift j
  let x := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i k :: Γ.map Fm.shift
  have left := congrInst3 (Γ := Δ) (matrix f) (.eqRefl i) (fst_pair k x) (snd_pair k x)
  have right : Δ ⊢[PRAAx] inst2 (reverseBody g) i (GaussianRationalFiniteSumReversal.data k x) ≐
      inst2 f (succ (monus k (succ i))) x := by
    simpa only [g, inst2_shiftBody] using reverse_body_at (Γ := Δ) g i k x
  have index := (lower_difference i k (le_of_lt hi)).eqTrans (Common.monus_succ_of_lt hi)
  simpa only [Δ, k, x, i, Syn.shift] using left.eqTrans (by
    rw [matrix_at]
    exact (congrInst2 f index (.eqRefl x)).eqTrans right.eqSymm)

private theorem square_step (f : PTm 2) (j z : PTm n) :
    Γ ⊢[PRAAx] rowFirst (matrix f) (succ j) (succ j) z ≐ qadd (rowFirst (matrix f) j j z) (bilateral f j z) := by
  let g := matrix f
  have columnAdd := (GaussianRationalFubini.fubini (Γ := Γ) g j (succ j) z).eqTrans
    ((column_first_succ g j j z).eqTrans
      (qadd_congr (GaussianRationalFubini.fubini g j j z).eqSymm (column_to_prefix f j z)))
  have center : Γ ⊢[PRAAx] inst3 g j j z ≐ inst2 f zero z := by
    unfold g
    rw [matrix_at]
    exact congrInst2 f ((upper_difference j j (le_refl _)).eqTrans (le_refl _)) (.eqRefl _)
  have rowAdd := (row_succ (Γ := Γ) g j j z).eqTrans (qadd_congr (row_to_prefix f j z) center)
  have split := (row_first_succ (Γ := Γ) g j (succ j) z).eqTrans (qadd_congr columnAdd rowAdd)
  exact split.eqTrans (by unfold bilateral; ipra_gauss_eq)

def squareLaw (f : PTm 2) (j z : PTm n) : Fm PTm n :=
  rowFirst (matrix f) j j z ≐ sum (prefixBody f) j z
ipra_subst squareLaw

theorem square_as_prefixes (f : PTm 2) (j z : PTm n) :
    Γ ⊢[PRAAx] squareLaw f j z := by
  have all : Γ ⊢[PRAAx] .all (squareLaw f (var 0) (Syn.shift z)) := by
    ipra_qfind [subst_squareLaw]
    · exact (row_first_zero_rows (matrix f) zero z).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm
    · rw [squareLaw] at *
      refine (square_step f _ _).eqTrans ?_
      exact (qadd_congr Prf.hyp0 (by rw [bilateral_at]; exact .eqRefl _)).eqTrans
        (GaussianRationalFiniteSum.sum_succ (prefixBody f) _ _).eqSymm
  simpa only [subst_squareLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE j

/-- Code-level equality of the actual weighted pair sum and the
arithmetic mean of the literal bilateral Fourier prefixes. -/
theorem cesaro_prefixes (f : PTm 2) (M z : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] qmul (weight one one M) (sum (modelBody f) (M*M) (modelData M z)) ≐
      qmul (weight one one M) (sum (prefixBody f) M z) := by
  apply qmul_congr (.eqRefl _)
  refine (?_ : Γ ⊢[PRAAx] sum (modelBody f) (M*M) (modelData M z) ≐ flatSum (matrix f) M M z).eqTrans
    ((flat_eq_row_first (matrix f) M M z hM).eqTrans (square_as_prefixes f M z))
  unfold flatSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] using [Syn.shift, subst_pairT, subst_modelData, PTm.subst_mul]
  let k := Syn.shift M
  let x := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (k*k) :: Γ.map Fm.shift
  have eq := flat_body_at (Γ := Δ) (matrix f) k i x
  rw [matrix_at] at eq
  exact (model_at f k x i).eqTrans eq.eqSymm

#print axioms cesaro_prefixes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCesaro
