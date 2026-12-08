import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotBranchOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct

/-!
# Prefix sums over the columns of a profile, and the coefficient reader of one filling column

For a profile `p`, an interlacing word `w`, a restored row `u` and a radix `b`:

* `topAtom b p w u j` is `removed p w j * b ^ pairT u (shorterHeight p w j)`: the Kronecker exponent
  of the variable in the restored box of column `j` (row `u`, last position), or zero if the word
  does not shorten column `j`;
* `topPrefix b p w u J` is the sum of the top atoms of the first `J` columns;
* `heightPrefix p J` is the sum of the heights of the first `J` columns;
* `upperPrefix p w J` (from `SourceCoefficientReductionPivotBranchOrder`) is the sum of the upper
  atoms; `upper_prefix_succ` and `upper_prefix_full` restate its recurrence and its value
  `upperRowCode p w` at the column count.

For a filling column `c` (a pair of a label matrix and a height) and a radix `b`,
`columnMinor c b` and `columnDegree c b` are the coefficient buffer and the degree bound that the
fold `fillingPolynomial` multiplies in, and `columnCoefficient c b x` is the coefficient of degree
`x` of that buffer.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotPrefix

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open SourceCoefficientReductionPivotBranchOrder (upperPrefix subst_upperPrefix atomBody atom_body_at)
open TerminalBorderingColumns
  (columnCount heightAt subst_heightAt removed subst_removed shorterHeight subst_shorterHeight)
open TerminalBorderingProjectedExponent (upperAtom upperRowCode)
open TerminalFillingPolynomialMinor (polynomialMinor subst_polynomialMinor horizon subst_horizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The top exponent -/

/-- The Kronecker exponent of the variable in the restored box of column `j`. -/
def topAtom (b p w u j : PTm n) : PTm n := removed p w j * pw b (pairT u (shorterHeight p w j))

ipra_subst topAtom [PTm.subst_mul, subst_removed, pw, subst_ap2, subst_pairT, subst_shorterHeight]

/-- The summand program of `topPrefix`. -/
def topBody : PTm 2 :=
  topAtom (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

/-- The sum of the top atoms of the first `J` columns. -/
def topPrefix (b p w u J : PTm n) : PTm n := ap2 (sumF topBody) J (pairT b (pairT p (pairT w u)))

ipra_subst topPrefix [subst_ap2, subst_pairT]

theorem top_body_at (b p w u j : PTm n) :
    Γ ⊢[PRAAx] inst2 topBody j (pairT b (pairT p (pairT w u))) ≐ topAtom b p w u j := by
  simp only [topBody, inst2, subst_topAtom, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) b (pairT p (pairT w u))
  have rest := tail.sndE
  ipra_congr (topAtom (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair b (pairT p (pairT w u)), tail.fstE, rest.fstE, rest.sndE, .eqRefl j] using [subst_topAtom]

theorem top_prefix_zero (b p w u : PTm n) : Γ ⊢[PRAAx] topPrefix b p w u zero ≐ zero :=
  sum_zero _ _

theorem top_prefix_succ (b p w u J : PTm n) :
    Γ ⊢[PRAAx] topPrefix b p w u (succ J) ≐ topPrefix b p w u J + topAtom b p w u J :=
  (sum_succ' topBody J (pairT b (pairT p (pairT w u)))).eqTrans (congrAdd (.eqRefl _) (top_body_at b p w u J))

/-! ## The upper exponent -/

theorem upper_prefix_zero (p w : PTm n) : Γ ⊢[PRAAx] upperPrefix p w zero ≐ zero :=
  sum_zero _ _

theorem upper_prefix_succ (p w J : PTm n) :
    Γ ⊢[PRAAx] upperPrefix p w (succ J) ≐ upperPrefix p w J + upperAtom p w J :=
  (sum_succ' atomBody J (pairT p w)).eqTrans (congrAdd (.eqRefl _) (atom_body_at p w J))

/-- At the column count the prefix sum of the upper atoms is the upper row code. -/
theorem upper_prefix_full (p w : PTm n) : Γ ⊢[PRAAx] upperPrefix p w (columnCount p) ≐ upperRowCode p w :=
  .eqRefl _

/-! ## The heights -/

/-- The summand program of `heightPrefix`. -/
def heightBody : PTm 2 := heightAt (var 1) (var 0)

/-- The sum of the heights of the first `J` columns. -/
def heightPrefix (p J : PTm n) : PTm n := ap2 (sumF heightBody) J p

ipra_subst heightPrefix [subst_ap2]

theorem height_body_at (p j : PTm n) : inst2 heightBody j p = heightAt p j := by
  simp only [heightBody, inst2, subst_heightAt, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem height_prefix_zero (p : PTm n) : Γ ⊢[PRAAx] heightPrefix p zero ≐ zero :=
  sum_zero _ _

theorem height_prefix_succ (p J : PTm n) :
    Γ ⊢[PRAAx] heightPrefix p (succ J) ≐ heightPrefix p J + heightAt p J := by
  have step := sum_succ' (Γ := Γ) heightBody J p
  rwa [height_body_at] at step

private theorem height_prefix_add (p J k : PTm n) :
    Γ ⊢[PRAAx] le (heightPrefix p J) (heightPrefix p (J + k)) := by
  ipra_qfind_at k with (le (heightPrefix (Syn.shift p) (Syn.shift J)) (heightPrefix (Syn.shift p) (Syn.shift J + var 0)))
    (le_QF _ _) [subst_le, subst_heightPrefix, PTm.subst_add]
  · exact le_congr (.eqRefl _) (congrAp2 (sumF heightBody) (add_zero J).eqSymm (.eqRefl p)) (le_refl _)
  · ipra_step [ih]
    exact le_trans ih (le_congr (.eqRefl _)
      ((height_prefix_succ _ _).eqSymm.eqTrans
        (congrAp2 (sumF heightBody) (add_succ _ _).eqSymm (.eqRefl _))) (le_add_right _ _))

/-- The sum of the heights of a shorter prefix of the columns is smaller. -/
theorem height_prefix_mono (p J K : PTm n) (h : Γ ⊢[PRAAx] le J K) :
    Γ ⊢[PRAAx] le (heightPrefix p J) (heightPrefix p K) :=
  le_congr (.eqRefl _) (congrAp2 (sumF heightBody) (eq_add_of_le h).eqSymm (.eqRefl p))
    (height_prefix_add p J (monus K J))

/-! ## One column of a filling -/

/-- The coefficient buffer of the minor of a filling column, at its computed horizon. -/
def columnMinor (c b : PTm n) : PTm n := polynomialMinor (fstT c) b (sndT c) (horizon (fstT c) b (sndT c))

/-- The degree bound of the coefficient buffer of a filling column. -/
def columnDegree (c b : PTm n) : PTm n := sndT c * horizon (fstT c) b (sndT c)

/-- The coefficient of degree `x` of the minor of a filling column. -/
def columnCoefficient (c b x : PTm n) : PTm n := exponentCoefficient (columnMinor c b) (columnDegree c b) x

ipra_subst columnMinor [subst_polynomialMinor, subst_horizon, subst_fstT, subst_sndT]
ipra_subst columnDegree [PTm.subst_mul, subst_horizon, subst_fstT, subst_sndT]
ipra_subst columnCoefficient [subst_exponentCoefficient, subst_columnMinor, subst_columnDegree]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotPrefix
