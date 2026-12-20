import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.EvalTactics

/-! A finite leftward Laplace step uses two exact orders of summation.
The same weighted Taylor terms can be folded by integration node or
by order, and positive moments only increase with the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianFiniteLaplaceMoments

open_ipra
open GaussianPositiveExponentialProduct (positive_coefficient scalar_le_add)
open GaussianPositiveRealArithmetic
  (positive positive_congr positive_multiply positive_sum positive_term positiveTerms subst_positiveTerms)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr subst_sum termsEqual term_equal_at subst_termsEqual)
open GaussianRationalFubini (row rowFirst column columnFirst columnBody)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPolynomialExponential (scalarBody scalar_body_at)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianScalarExponentialDiagonal (coefficient coefficient_zero coefficient_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianRealPart (real_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Weighted Taylor coefficient of order `k` at node `i`. -/
def entry (weight argument : PTm 2) (i k x : PTm n) : PTm n :=
  qmul (inst2 weight i x) (coefficient (inst2 argument i x) k)

ipra_subst entry [coefficient, GaussianRationalPolynomialExponential.subst_inverseFactorial]

def matrix (weight argument : PTm 2) : PTm 3 := entry weight argument (var 0) (var 1) (var 2)

theorem matrix_entry (weight argument : PTm 2) (i k x : PTm n) :
    inst3 (matrix weight argument) i k x = entry weight argument i k x := by
  simp only [matrix,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

/-- Read the actual finite weighted exponential polynomial at one node. -/
theorem node_expansion (weight argument : PTm 2) (i J x : PTm n) :
    Γ ⊢[PRAAx] row (matrix weight argument) i J x ≐
      qmul (inst2 weight i x) (sum scalarBody J (inst2 argument i x)) := by
  ipra_qsum_congr [hk]
  simp only [matrix_entry, scalar_body_at]
  exact .eqRefl _

/-- The literal node-first quadrature of exponential polynomials. -/
def shiftedBody (weight argument : PTm 2) : PTm 2 :=
  let i := var 0
  let J := fstT (var 1)
  let x := sndT (var 1)
  qmul (inst2 weight i x) (sum scalarBody J (inst2 argument i x))

def shiftedPrefix (weight argument : PTm 2) (N J x : PTm n) : PTm n :=
  sum (shiftedBody weight argument) N (pairT J x)

theorem shifted_entry (weight argument : PTm 2) (i J x : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftedBody weight argument) i (pairT J x) ≐
      qmul (inst2 weight i x) (sum scalarBody J (inst2 argument i x)) := by
  ipra_eval [shiftedBody, subst_qmul, subst_sum, subst_inst2]
  exact qmul_congr (congrInst2 weight (.eqRefl _) (snd_pair J x))
    (sum_index_congr scalarBody (.eqRefl _) (congrInst2 argument (.eqRefl _) (snd_pair J x)))

/-- Transpose the actual finite Laplace Taylor quadrature to its moment
columns, with the same node and Taylor cutoffs on both sides. -/
theorem shifted_prefix_as_moments (weight argument : PTm 2) (N J x : PTm n) :
    Γ ⊢[PRAAx] shiftedPrefix weight argument N J x ≐ columnFirst (matrix weight argument) N J x := by
  refine (show Γ ⊢[PRAAx] shiftedPrefix weight argument N J x ≐ rowFirst (matrix weight argument) N J x from ?_).eqTrans
    (GaussianRationalFubini.fubini (matrix weight argument) N J x)
  ipra_qsum_congr [hi] using [shiftedPrefix]
  exact (shifted_entry weight argument (var 0) (Syn.shift J) (Syn.shift x)).eqTrans
    (node_expansion weight argument (var 0) (Syn.shift J) (Syn.shift x)).eqSymm

/-- The entry of degree zero is the weight: `W_i·(b_i^0/0!) ≐ 1·W_i`. -/
theorem zero_entry (W b : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] entry W b i zero x ≐ qmul qone (inst2 W i x) :=
  (qmul_congr (.eqRefl _) (coefficient_zero _)).eqTrans (qmul_commutative _ _)

/-- **The moment of degree zero is the sum of the weights.** -/
theorem zeroth_column_mass (W b : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] column (matrix W b) zero N x ≐ sum W N x := by
  refine Prf.eqTrans ?_ ((qmul_commutative qone (sum W N x)).eqTrans
    (GaussianReciprocalHorner.qmul_one_right _ (sum_canonical W N x)))
  ipra_qsum_congr [hi]
  rw [matrix_entry]
  exact zero_entry W b (var 0) (Syn.shift x)

/-- The entry depends only on the values of the weight and of the argument at the node. -/
theorem entry_equal (w' a' w a : PTm 2) (i k x y : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w' i x ≐ inst2 w i y) (ha : Γ ⊢[PRAAx] inst2 a' i x ≐ inst2 a i y) :
    Γ ⊢[PRAAx] entry w' a' i k x ≐ entry w a i k y :=
  qmul_congr hw (coefficient_congr ha (.eqRefl k))

/-- **The moment depends only on the values of the weights and of the arguments on the node
range.** -/
theorem column_equal (w' a' w a : PTm 2) (j N x y : PTm n)
    (hw : Γ ⊢[PRAAx] termsEqual w' w N x y) (ha : Γ ⊢[PRAAx] termsEqual a' a N x y) :
    Γ ⊢[PRAAx] column (matrix w' a') j N x ≐ column (matrix w a) j N y := by
  ipra_qsum_congr [hi] with [hw, ha] using [subst_termsEqual]
  rw [matrix_entry, matrix_entry]
  exact entry_equal w' a' w a (var 0 : PTm (n+1)) _ _ _ (term_equal_at _ _ _ _ _ (var 0) hw hi)
    (term_equal_at _ _ _ _ _ (var 0) ha hi)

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

/-- Every term of a moment column is nonnegative on a positive window. -/
theorem positive_column_terms (weight argument : PTm 2) (j N x : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x) :
    Γ ⊢[PRAAx] positiveTerms (columnBody (matrix weight argument)) N (pairT j x) := by
  unfold positiveTerms
  ipra_enter [i] with [hw,ha] using [subst_positiveTerms,subst_inst2,subst_pairT]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have read := congrInst3 (Γ := Δ) (matrix weight argument) (.eqRefl (var 0))
    (fst_pair (Syn.shift j) (Syn.shift x)) (snd_pair (Syn.shift j) (Syn.shift x))
  simp only [matrix_entry] at read ⊢
  apply positive_congr read.eqSymm
  exact positive_multiply _ _ (positive_term weight _ _ _ hw i)
    (positive_coefficient _ _ (positive_term argument _ _ _ ha i))

theorem positive_moment (weight argument : PTm 2) (j N x : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x) :
    Γ ⊢[PRAAx] positive (column (matrix weight argument) j N x) :=
  positive_sum _ _ _ (positive_column_terms weight argument j N x hw ha)

/-- A Taylor moment on a smaller cutoff is dominated by the original
moment on the full positive integration window. -/
theorem moment_cutoff_order (weight argument : PTm 2) (j M N x : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hw : Γ ⊢[PRAAx] positiveTerms weight N x)
    (ha : Γ ⊢[PRAAx] positiveTerms argument N x) :
    Γ ⊢[PRAAx] rationalLE (fstT (column (matrix weight argument) j M x))
      (fstT (column (matrix weight argument) j N x)) :=
  positive_prefix_order _ _ _ _ hMN (positive_column_terms weight argument j N x hw ha)

#print axioms shifted_prefix_as_moments
#print axioms zeroth_column_mass
#print axioms positive_moment
#print axioms moment_cutoff_order

end LeanProofs.IPRA.Analysis.GaussianFiniteLaplaceMoments
