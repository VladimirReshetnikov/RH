import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-! A finite leftward Laplace step uses two exact orders of summation.
The same weighted Taylor terms can be folded by integration node or
by order, and positive moments only increase with the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceMoments

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveExponentialProduct (positive_coefficient scalar_le_add)
open GaussianPositiveRealArithmetic
  (positive positive_congr positive_multiply positive_sum positive_term positiveTerms subst_positiveTerms)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum
  (multiplyBody multiply_body_at sum sum_canonical sum_congr_bounded sum_index_congr sum_multiply subst_sum termsEqual)
open GaussianRationalFubini (row rowBody row_entry row_sum_at rowFirst column columnBody column_entry columnFirst)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMatrixFiniteSums (sum_split)
open GaussianRationalPolynomialExponential (scalarBody scalar_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarExponentialDiagonal (coefficient)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianRealPart (real_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `weight` contains the positive density times the original Euler
kernel and quadrature weight. `argument` is the leftward shift times
the nonnegative integration node. -/
def entry (weight argument : PTm 2) (i k x : PTm n) : PTm n :=
  qmul (inst2 weight i x) (coefficient (inst2 argument i x) k)

ipra_subst entry [coefficient, GaussianRationalPolynomialExponential.subst_inverseFactorial]

def matrix (weight argument : PTm 2) : PTm 3 := entry weight argument (var 0) (var 1) (var 2)

private theorem matrix_entry (weight argument : PTm 2) (i k x : PTm n) :
    inst3 (matrix weight argument) i k x = entry weight argument i k x := by
  simp only [matrix,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

/-- Read the actual finite weighted exponential polynomial at one node. -/
theorem node_expansion (weight argument : PTm 2) (i J x : PTm n) :
    Γ ⊢[PRAAx] row (matrix weight argument) i J x ≐
      qmul (inst2 weight i x) (sum scalarBody J (inst2 argument i x)) := by
  let w := inst2 weight i x
  let z := inst2 argument i x
  have byTerms : Γ ⊢[PRAAx] row (matrix weight argument) i J x ≐
      sum (multiplyBody scalarBody) J (pairT w z) := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [k] using [termsEqual,subst_inst2,subst_pairT,w,z]
    let Δ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift
    have read := congrInst3 (Γ := Δ) (matrix weight argument)
      (fst_pair (Syn.shift i) (Syn.shift x)) (.eqRefl (var 0)) (snd_pair (Syn.shift i) (Syn.shift x))
    simp only [matrix_entry] at read ⊢
    have direct := multiply_body_at (Γ := Δ) scalarBody (Syn.shift w) (var 0) (Syn.shift z)
    rw [scalar_body_at] at direct
    have wRead : Syn.shift w = inst2 weight (Syn.shift i) (Syn.shift x) := subst_inst2 _ _ _ _
    have zRead : Syn.shift z = inst2 argument (Syn.shift i) (Syn.shift x) := subst_inst2 _ _ _ _
    rw [wRead,zRead] at direct
    exact read.eqTrans direct.eqSymm
  exact byTerms.eqTrans (sum_multiply scalarBody w J z)

/-- The literal node-first quadrature of exponential polynomials. -/
def shiftedBody (weight argument : PTm 2) : PTm 2 :=
  let i := var 0
  let J := fstT (var 1)
  let x := sndT (var 1)
  qmul (inst2 weight i x) (sum scalarBody J (inst2 argument i x))

def shiftedPrefix (weight argument : PTm 2) (N J x : PTm n) : PTm n :=
  sum (shiftedBody weight argument) N (pairT J x)

private theorem shifted_entry (weight argument : PTm 2) (i J x : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftedBody weight argument) i (pairT J x) ≐
      qmul (inst2 weight i x) (sum scalarBody J (inst2 argument i x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT J x] (shiftedBody weight argument) ≐ _
  simp only [shiftedBody,subst_qmul,subst_sum,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr (congrInst2 weight (.eqRefl _) (snd_pair J x))
    (sum_index_congr scalarBody (fst_pair J x) (congrInst2 argument (.eqRefl _) (snd_pair J x)))

/-- Transpose the actual finite Laplace Taylor quadrature to its moment
columns, with the same node and Taylor cutoffs on both sides. -/
theorem shifted_prefix_as_moments (weight argument : PTm 2) (N J x : PTm n) :
    Γ ⊢[PRAAx] shiftedPrefix weight argument N J x ≐ columnFirst (matrix weight argument) N J x := by
  refine (show Γ ⊢[PRAAx] shiftedPrefix weight argument N J x ≐ rowFirst (matrix weight argument) N J x from ?_).eqTrans
    (GaussianRationalFubini.fubini (matrix weight argument) N J x)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [i] using [termsEqual,subst_inst2,subst_pairT]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have read := row_sum_at (Γ := Δ) (matrix weight argument) (var 0) (Syn.shift J) (Syn.shift x)
  rw [GaussianRationalFubini.row_sum_body_at] at read
  exact (shifted_entry weight argument (var 0) (Syn.shift J) (Syn.shift x)).eqTrans
    ((node_expansion weight argument (var 0) (Syn.shift J) (Syn.shift x)).eqSymm.eqTrans read.eqSymm)

/-- The same positive quadrature truncated earlier gives a smaller
real moment. Positivity is only needed before the actual later cutoff. -/
theorem positive_prefix_order (f : PTm 2) (M N x : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (h : Γ ⊢[PRAAx] positiveTerms f N x) :
    Γ ⊢[PRAAx] rationalLE (fstT (sum f M x)) (fstT (sum f N x)) := by
  let K := monus N M
  let b := offB f
  let y := pairT M x
  have address : Γ ⊢[PRAAx] N ≐ M+K := eq_add_of_le hMN
  have suffix : Γ ⊢[PRAAx] positiveTerms b K y := by
    unfold positiveTerms
    ipra_enter [i] with [h,address] using [subst_positiveTerms,K,y,subst_inst2,subst_pairT]
    let Δ := lt (var 0) (monus (Syn.shift N) (Syn.shift M)) :: Γ.map Fm.shift
    have inRange : Δ ⊢[PRAAx] lt (Syn.shift M+var 0) (Syn.shift N) := by
      refine lt_congr (.eqRefl _) address.eqSymm ?_
      simp only [Syn.shift]
      ipra_le sl (i : Δ ⊢[PRAAx] lt (var 0) (monus (Syn.shift N) (Syn.shift M)))
    exact positive_congr (offset_at f (Syn.shift M) (var 0) (Syn.shift x)).eqSymm
      (positive_term f (Syn.shift N) (Syn.shift x) (Syn.shift M+var 0) h inRange)
  have read := ((sum_index_congr f address (.eqRefl x)).eqTrans (GaussianRationalMatrixFiniteSums.sum_split f M K x))
  have readReal := (congrFst read).eqTrans (real_add _ _)
  exact rationalLE_congr (.eqRefl _) readReal.eqSymm
    (scalar_le_add _ _ (sum_canonical f M x).andE₂.andE₁ (positive_sum b K y suffix).andE₂)

/-- A Taylor moment on a smaller cutoff is dominated by the original
moment on the full positive integration window. -/
theorem moment_cutoff_order (weight argument : PTm 2) (j M N x : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hw : Γ ⊢[PRAAx] positiveTerms weight N x)
    (ha : Γ ⊢[PRAAx] positiveTerms argument N x) :
    Γ ⊢[PRAAx] rationalLE (fstT (column (matrix weight argument) j M x))
      (fstT (column (matrix weight argument) j N x)) := by
  apply positive_prefix_order _ _ _ _ hMN
  unfold positiveTerms
  ipra_enter [i] with [hw,ha] using [subst_positiveTerms,subst_inst2,subst_pairT]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have read := congrInst3 (Γ := Δ) (matrix weight argument) (.eqRefl (var 0))
    (fst_pair (Syn.shift j) (Syn.shift x)) (snd_pair (Syn.shift j) (Syn.shift x))
  simp only [matrix_entry] at read ⊢
  apply positive_congr read.eqSymm
  exact positive_multiply _ _ (positive_term weight _ _ _ hw i)
    (positive_coefficient _ _ (positive_term argument _ _ _ ha i))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceMoments
