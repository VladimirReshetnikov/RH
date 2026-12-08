import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerClassSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernelCircleAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelTableSum
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedExponentialFoldComparison
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-!
# The coefficient table of the head of the class sum

For a level `q`, a logarithm clock `l` of the von Mangoldt weights, a mesh `jm` of the rational
logarithms, a degree `d`, a point `c` (the pole) and a number `m` of rows, the row with the index
`t = 1, …, m` is the polynomial in `z`

    rowTerm q l jm d c t (z) = C_t · Σ_{k ≤ d} (-log t · (z - c))^k / k!,
    C_t = logWeight l t · progressionValue q t · (1/t),

where `-log t` is the rational logarithm `QuarticTaylorCoefficientProgram.negativeLog jm t`. This
is the truncated exponential polynomial of `Λ(t)·[t ≡ 1 mod q]·(count q + 1)·t^(-1-(z-c))`.

* `plusTable q l jm d c m` is the sum of the rows `t = 1, …, m`
  (`PrimeWindowTowerModelTableSum.tableSum`), and `headTable q l jm d c m` is its negative.
* `row_term_evaluation`: the value of a row at `z` is
  `C_t · scalarSum (negativeLog jm t · (z - c)) d`.
* `plus_table_length`, `head_table_length`: both tables have the length `d + 1` (written
  `succ (d*one)`).
* `plus_table_evaluation`: the value of `plusTable` at `z` is the finite sum of the values of the
  rows, `sum (valueBody rowF) m (pairT (headData q l jm d c) z)`; `row_value_at` evaluates its
  summands.
* `head_table_evaluation`: `headTable(z) = (-1)·plusTable(z)`.

The module proves no comparison with the sampled weights of the class sum and no bound.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHeadTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalCoefficientScaling (evaluation_linearity scaled scaled_length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (canonical evaluate qadd qadd_canonical qmul qmul_canonical)
open GaussianRationalMetric (qnegative qnegative_canonical qsub)
open GaussianRationalMonicReduction (singleton singleton_evaluation singleton_length)
open GaussianRationalPolynomialBuffers (added added_evaluation added_length appendZero
  append_evaluation append_length leftPad pad_evaluation pad_length)
open GaussianRationalPolynomialExponential (polynomial polynomial_evaluation polynomial_length
  scalarBody scalarSum)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootAlgebra (equal_of_values im_add im_mul im_neg im_scale re_add re_mul re_neg
  re_scale)
open GaussianTranslatedNonconstant (recode_eq)
open QuarticTaylorCoefficientProgram (negativeLog)
open RetainedCharacterProgressionColumn (progressionValue)
open RetainedEulerWeightedProduct (logWeight)
open RetainedTaylorAnchorFold (reciprocal)
open PrimeWindowTowerKernelCircleAlgebra (Rep)
open PrimeWindowTowerModelTableSum (tableSum table_sum_evaluation table_sum_length valueBody
  value_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## One row -/

/-- The coefficient table of the linear polynomial `ν·z + μ`. -/
def linearTable (ν μ : PTm n) : PTm n :=
  added (appendZero (singleton ν)) (leftPad (singleton μ) one) two

/-- The coefficient table of `-log t·(z - c)`. -/
def rowExponent (jm c t : PTm n) : PTm n :=
  linearTable (negativeLog jm t) (qnegative (qmul (negativeLog jm t) c))

/-- The coefficient `logWeight l t · progressionValue q t · (1/t)` of the row `t`. -/
def rowCoefficient (q l t : PTm n) : PTm n :=
  qmul (qmul (logWeight l t) (progressionValue q t)) (reciprocal one t)

/-- The coefficient table of the row `t`. -/
def rowTerm (q l jm d c t : PTm n) : PTm n :=
  scaled (polynomial (rowExponent jm c t) one d) (rowCoefficient q l t)

ipra_subst linearTable
ipra_subst rowExponent
ipra_subst rowCoefficient
ipra_subst rowTerm

theorem linear_length (ν μ : PTm n) : Γ ⊢[PRAAx] length (linearTable ν μ) ≐ succ one :=
  added_length _ _ _

/-- The value of the linear table with canonical coefficients. -/
theorem linear_evaluation (ν μ z : PTm n) (hν : Γ ⊢[PRAAx] canonical ν)
    (hμ : Γ ⊢[PRAAx] canonical μ) :
    Γ ⊢[PRAAx] evaluate (linearTable ν μ) z ≐ qadd (qmul ν z) μ := by
  have hA : Γ ⊢[PRAAx] length (appendZero (singleton ν)) ≐ two :=
    (append_length _).eqTrans (congrSucc (singleton_length _))
  have hB : Γ ⊢[PRAAx] length (leftPad (singleton μ) one) ≐ two :=
    (pad_length _ one).eqTrans
      ((congrAdd (.eqRefl one) (singleton_length _)).eqTrans (by ipra_ring))
  exact (added_evaluation _ _ _ z hA hB).eqTrans
    (qadd_congr
      ((append_evaluation _ z).eqTrans
        (qmul_congr ((singleton_evaluation _ z).eqTrans (recode_eq _ hν)) (.eqRefl z)))
      ((pad_evaluation _ one z).eqTrans ((singleton_evaluation _ z).eqTrans (recode_eq _ hμ))))

/-- `ν·z - ν·c = ν·(z - c)`. -/
theorem factor_difference (ν z c : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul ν z) (qnegative (qmul ν c)) ≐ qmul ν (qsub z c) := by
  let L : Rep Γ := ((Rep.raw ν).times (Rep.raw z)).plus ((Rep.raw ν).times (Rep.raw c)).minus
  let R : Rep Γ := (Rep.raw ν).times ((Rep.raw z).plus (Rep.raw c).minus)
  have e : Γ ⊢[PRAAx] L.q ≐ R.q := by
    apply Rep.equal L R (qadd_canonical _ _) (qmul_canonical _ _)
    apply equal_of_values <;>
      simp only [L, R, Rep.raw, Rep.times, Rep.plus, Rep.minus, re_add, im_add, re_mul, im_mul,
        re_scale, im_scale, re_neg, im_neg] <;>
      ipra_simps <;> ring
  exact e

theorem row_exponent_length (jm c t : PTm n) :
    Γ ⊢[PRAAx] length (rowExponent jm c t) ≐ succ one := linear_length _ _

/-- **The exponent of a row.** -/
theorem row_exponent_evaluation (jm c t z : PTm n) :
    Γ ⊢[PRAAx] evaluate (rowExponent jm c t) z ≐ qmul (negativeLog jm t) (qsub z c) :=
  (linear_evaluation _ _ z (qmul_canonical _ _) (qnegative_canonical _)).eqTrans
    (factor_difference _ z c)

theorem row_term_length (q l jm d c t : PTm n) :
    Γ ⊢[PRAAx] length (rowTerm q l jm d c t) ≐ succ (d*one) :=
  (scaled_length _ _).eqTrans (polynomial_length _ _ _)

/-- **The value of a row.** -/
theorem row_term_evaluation (q l jm d c t z : PTm n) :
    Γ ⊢[PRAAx] evaluate (rowTerm q l jm d c t) z ≐
      qmul (rowCoefficient q l t) (scalarSum (qmul (negativeLog jm t) (qsub z c)) d) :=
  (evaluation_linearity _ _ z).eqTrans
    (qmul_congr (.eqRefl _)
      ((polynomial_evaluation _ _ _ z (row_exponent_length jm c t)).eqTrans
        (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _)
          (row_exponent_evaluation jm c t z))))

/-! ## The family of rows -/

/-- The parameter of the family of rows. -/
def headData (q l jm d c : PTm n) : PTm n := pairT q (pairT l (pairT jm (pairT d c)))

/-- The row with the index `i` (that is, `t = i + 1`) at a packed parameter `y`. -/
def rowTable (i y : PTm n) : PTm n :=
  rowTerm (fstT y) (fstT (sndT y)) (fstT (sndT (sndT y))) (fstT (sndT (sndT (sndT y))))
    (sndT (sndT (sndT (sndT y)))) (succ i)

ipra_subst headData
ipra_subst rowTable

/-- The family of rows as a primitive recursive function of the index and the parameter. -/
def rowF : PR 2 := PTm.toPR (rowTable (var 0) (var 1))

theorem row_program (i y : PTm n) : Γ ⊢[PRAAx] ap2 rowF i y ≐ rowTable i y := by
  simpa [rowF, ap2] using toPR_eq (Γ := Γ) (rowTable (var 0) (var 1) : PTm 2) ![i,y]

theorem row_term_congr {q q' l l' jm jm' d d' c c' t t' : PTm n}
    (hq : Γ ⊢[PRAAx] q ≐ q') (hl : Γ ⊢[PRAAx] l ≐ l') (hj : Γ ⊢[PRAAx] jm ≐ jm')
    (hd : Γ ⊢[PRAAx] d ≐ d') (hc : Γ ⊢[PRAAx] c ≐ c') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] rowTerm q l jm d c t ≐ rowTerm q' l' jm' d' c' t' := by
  ipra_congr (rowTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6) with
    [hq, hl, hj, hd, hc, ht]

/-- The row with the index `i` at the parameter `headData q l jm d c`. -/
theorem row_at (q l jm d c i : PTm n) :
    Γ ⊢[PRAAx] ap2 rowF i (headData q l jm d c) ≐ rowTerm q l jm d c (succ i) := by
  let y := headData q l jm d c
  have e1 : Γ ⊢[PRAAx] sndT y ≐ pairT l (pairT jm (pairT d c)) := snd_pair _ _
  have e2 : Γ ⊢[PRAAx] sndT (sndT y) ≐ pairT jm (pairT d c) :=
    (congrSnd e1).eqTrans (snd_pair _ _)
  have e3 : Γ ⊢[PRAAx] sndT (sndT (sndT y)) ≐ pairT d c := (congrSnd e2).eqTrans (snd_pair _ _)
  exact (row_program i y).eqTrans
    (row_term_congr (fst_pair _ _) ((congrFst e1).eqTrans (fst_pair _ _))
      ((congrFst e2).eqTrans (fst_pair _ _)) ((congrFst e3).eqTrans (fst_pair _ _))
      ((congrSnd e3).eqTrans (snd_pair _ _)) (.eqRefl _))

/-- All rows at one parameter have the same length. -/
theorem row_length (o y : PTm n) :
    Γ ⊢[PRAAx] length (ap2 rowF o y) ≐ succ (fstT (sndT (sndT (sndT y)))*one) :=
  (congrFst (row_program o y)).eqTrans (row_term_length _ _ _ _ _ _)

theorem row_lengths {m : ℕ} {Δ : List (Fm PTm m)} (o y : PTm m) :
    Δ ⊢[PRAAx] length (ap2 rowF o y) ≐ length (ap2 rowF zero y) :=
  (row_length o y).eqTrans (row_length zero y).eqSymm

/-! ## The tables -/

/-- The coefficient table of the sum of the rows `t = 1, …, m`. -/
def plusTable (q l jm d c m : PTm n) : PTm n := tableSum rowF (headData q l jm d c) m

/-- The number `-1`. -/
def minusOne : PTm n := qnegative qone

/-- The coefficient table of the negative of the sum of the rows `t = 1, …, m`. -/
def headTable (q l jm d c m : PTm n) : PTm n := scaled (plusTable q l jm d c m) minusOne

ipra_subst plusTable
ipra_subst minusOne
ipra_subst headTable

theorem plus_table_length (q l jm d c m : PTm n) :
    Γ ⊢[PRAAx] length (plusTable q l jm d c m) ≐ succ (d*one) :=
  (table_sum_length rowF _ m).eqTrans
    ((congrFst (row_at q l jm d c zero)).eqTrans (row_term_length _ _ _ _ _ _))

/-- **The length of the head table.** -/
theorem head_table_length (q l jm d c m : PTm n) :
    Γ ⊢[PRAAx] length (headTable q l jm d c m) ≐ succ (d*one) :=
  (scaled_length _ _).eqTrans (plus_table_length q l jm d c m)

/-- **The value of the sum of the rows.** -/
theorem plus_table_evaluation (q l jm d c m z : PTm n) :
    Γ ⊢[PRAAx] evaluate (plusTable q l jm d c m) z ≐
      sum (valueBody rowF) m (pairT (headData q l jm d c) z) :=
  table_sum_evaluation rowF row_lengths _ m z

/-- **A summand of the value.** -/
theorem row_value_at (q l jm d c i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (valueBody rowF) i (pairT (headData q l jm d c) z) ≐
      qmul (rowCoefficient q l (succ i))
        (scalarSum (qmul (negativeLog jm (succ i)) (qsub z c)) d) :=
  (value_body_at rowF i _ z).eqTrans
    ((evaluate_congr (row_at q l jm d c i) (.eqRefl z)).eqTrans
      (row_term_evaluation q l jm d c (succ i) z))

/-- **The value of the head table.** -/
theorem head_table_evaluation (q l jm d c m z : PTm n) :
    Γ ⊢[PRAAx] evaluate (headTable q l jm d c m) z ≐
      qmul minusOne (evaluate (plusTable q l jm d c m) z) :=
  evaluation_linearity _ _ z

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHeadTable
