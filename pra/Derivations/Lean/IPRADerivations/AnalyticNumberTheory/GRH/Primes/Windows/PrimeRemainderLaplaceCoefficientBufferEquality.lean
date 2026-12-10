import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCoefficientBuffer
import IPRADerivations.Foundations.SequenceEquality

/-!
# Two quadratures with the same weights and arguments have the same coefficient buffer

Notation of `PrimeRemainderLaplaceCoefficientBuffer`: `buffer weight argument d N x` is the list of
the moments `Σ_{i<N} w_i(x)·a_i(x)^j/j!`, `j ≤ d` (highest degree first), of the quadrature with
the weight program `weight` and the argument program `argument` of `(node, datum)`.

## Results (arbitrary programs and terms, arbitrary context)

* `entry_equal`: the entry `w_i·a_i^k/k!` depends only on the values of the weight and of the
  argument at the node;
* `column_equal`: the moment `column (matrix w a) j N x` depends only on the values of the weights
  and of the arguments at the nodes `i < N`;
* `buffer_equal`: **if `w'_i(x) ≐ w_i(y)` and `a'_i(x) ≐ a_i(y)` for every `i < N`
  (`GaussianRationalFiniteSum.termsEqual`), then `buffer w' a' d N x ≐ buffer w a d N y`**: an
  equation between the two coefficient lists (codes), by
  `Foundations.SequenceEquality.sequence_equal`;
* `buffer_congr`: the degree and the node count may be replaced by equal terms.

Not proved here: nothing is assumed. Two programs, two data, the same degree and node count.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLaplaceCoefficientBufferEquality

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceEquality (agree sequence_equal)
open GaussianRationalFiniteSum (termsEqual subst_termsEqual term_equal_at)
open GaussianRationalFubini (column subst_column columnBody)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarExponentialDiagonal (coefficient_congr)
open PrimeRemainderPositiveLaplaceMoments (entry subst_entry matrix)
open PrimeRemainderLaplaceCoefficientBuffer (data subst_data coefficientBody buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matrix_at (weight argument : PTm 2) (i k x : PTm n) :
    inst3 (matrix weight argument) i k x = entry weight argument i k x := by
  simp only [matrix, inst3, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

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
  have terms : Γ ⊢[PRAAx] termsEqual (columnBody (matrix w' a')) (columnBody (matrix w a)) N
      (pairT j x) (pairT j y) := by
    unfold termsEqual
    ipra_enter [hi] with [hw, ha] using [subst_termsEqual, subst_pairT]
    refine (congrInst3 (matrix w' a') (.eqRefl (var 0 : PTm (n+1))) (fst_pair _ _)
      (snd_pair _ _)).eqTrans (.eqTrans ?_ (congrInst3 (matrix w a) (.eqRefl (var 0 : PTm (n+1)))
        (fst_pair _ _) (snd_pair _ _)).eqSymm)
    rw [matrix_at, matrix_at]
    exact entry_equal w' a' w a (var 0 : PTm (n+1)) _ _ _ (term_equal_at _ _ _ _ _ (var 0) hw hi)
      (term_equal_at _ _ _ _ _ (var 0) ha hi)
  exact GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ terms

/-- The body of the buffer at the index `j`: the moment of the exponent `d ∸ j`. -/
theorem body_at (weight argument : PTm 2) (d N x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (coefficientBody weight argument) j (data d N x) ≐
      column (matrix weight argument) (monus d j) N x := by
  have tails := snd_pair (Γ := Γ) d (pairT N x)
  simp only [coefficientBody, data, inst2, subst_column, PTm.subst_monus, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (column (matrix weight argument) (var 0) (var 1) (var 2) : PTm 3)
    with [congrMonus (fst_pair d (pairT N x)) (.eqRefl j), tails.fstE, tails.sndE]

/-- **Two quadratures with the same weights and arguments on the node range have the same
coefficient buffer.** -/
theorem buffer_equal (w' a' w a : PTm 2) (d N x y : PTm n)
    (hw : Γ ⊢[PRAAx] termsEqual w' w N x y) (ha : Γ ⊢[PRAAx] termsEqual a' a N x y) :
    Γ ⊢[PRAAx] buffer w' a' d N x ≐ buffer w a d N y := by
  unfold buffer
  refine sequence_equal _ _ _ _ _ ?_
  unfold agree
  ipra_enter [_hj] with [hw, ha] using [subst_termsEqual, subst_data]
  exact (body_at w' a' _ _ _ (var 0)).eqTrans
    ((column_equal w' a' w a _ _ _ _ hw ha).eqTrans (body_at w a _ _ _ (var 0)).eqSymm)

/-- The degree and the node count may be replaced by equal terms. -/
theorem buffer_congr (weight argument : PTm 2) (d N x d' N' : PTm n)
    (hd : Γ ⊢[PRAAx] d ≐ d') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] buffer weight argument d N x ≐ buffer weight argument d' N' x := by
  ipra_congr (buffer weight argument (var 0) (var 1) (var 2) : PTm 3) with [hd, hN, .eqRefl x]

#print axioms column_equal
#print axioms buffer_equal
#print axioms buffer_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLaplaceCoefficientBufferEquality
