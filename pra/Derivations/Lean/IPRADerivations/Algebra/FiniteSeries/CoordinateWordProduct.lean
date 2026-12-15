import IPRADerivations.Algebra.FiniteSeries.CoordinateWords

/-! # Rational vector representatives for the product of packed word series

The exact product uses the tensor, the two rational inputs and the
truncation parameters. It is independent of the prime and precision.
Each output of total degree j is cleared by the single factor b^j. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def wordInputs (T m d L X Y : PTm n) :=
  pairT (pairT (pairT T m) (pairT d L)) (pairT X Y)
ipra_subst wordInputs

private def pairBody : PTm 2 :=
  let x := fstT (var 1)
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := sndT x
  rationalWordPair (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (sndT (var 1)) (var 0)

private theorem pair_at (T m d L X Y j i : PTm n) :
    Γ ⊢[PRAAx] inst2 pairBody i (pairT (wordInputs T m d L X Y) j) ≐
      rationalWordPair T m d L X Y j i := by
  ipra_eval [pairBody,wordInputs,subst_rationalWordPair]

private def productRow : PTm 2 :=
  let m := sndT (fstT (fstT (var 1)))
  rationalVectorSum pairBody m (succ (var 0)) (pairT (var 1) (var 0))

def rationalWordProduct (T m d L X Y : PTm n) :=
  sequence productRow (wordLength d L) (wordInputs T m d L X Y)
ipra_subst rationalWordProduct [subst_sequence,subst_wordLength,subst_wordInputs]

theorem rational_word_product_at (T m d L X Y j : PTm n) (hj : Γ ⊢[PRAAx] lt j (wordLength d L)) :
    Γ ⊢[PRAAx] entry (rationalWordProduct T m d L X Y) j ≐
      rationalVectorSum pairBody m (succ j) (pairT (wordInputs T m d L X Y) j) := by
  refine (sequence_decode productRow hj).eqTrans ?_
  ipra_eval [productRow,wordInputs,subst_rationalVectorSum]

variable [Coefficients] [CoordinateCoefficients]

theorem cleared_word_product_at {p k b m R S T d L X Y A B j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hx : Γ ⊢[PRAAx] clearedWords p k b m d L X A)
    (hy : Γ ⊢[PRAAx] clearedWords p k b m d L Y B) (hj : Γ ⊢[PRAAx] lt j (wordLength d L)) :
    Γ ⊢[PRAAx] clearedTable p k (pw b (quo j (wordBlock d L))) m
      (entry (rationalWordProduct T m d L X Y) j)
      (entry (jetMul (pw p k) m R S (wordLength d L) A B) j) := by
  refine cleared_table_congr (rational_word_product_at _ _ _ _ _ _ _ hj)
    (jet_mul_at _ _ _ _ _ _ _ _ hj) ?_
  unfold cauchy
  rw [coordinate_sum]
  refine cleared_vector_sum _ _ _ _ _ _ _ _ _ hp ?_
  unfold clearedSummands
  ipra_enter [hi] with [hp,ht,hx,hy,hj] using [subst_prime,subst_tensorModel,subst_clearedWords,
    subst_wordLength,subst_clearedTable,subst_wordBlock,quo,pw,subst_wordInputs,subst_crossData]
  refine cleared_table_congr (pair_at _ _ _ _ _ _ _ _) (convolution_pair_at _ _ _ _ _ _ _ _) ?_
  exact cleared_word_pair hp ht hx hy hj hi

theorem cleared_word_product {p k b m R S T d L X Y A B : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hx : Γ ⊢[PRAAx] clearedWords p k b m d L X A)
    (hy : Γ ⊢[PRAAx] clearedWords p k b m d L Y B) :
    Γ ⊢[PRAAx] clearedWords p k b m d L (rationalWordProduct T m d L X Y)
      (jetMul (pw p k) m R S (wordLength d L) A B) := by
  refine .andI (jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed d L) hx.andE₁ hy.andE₁) ?_
  ipra_enter [hj] with [hp,ht,hx,hy] using [subst_prime,subst_tensorModel,subst_clearedWords,
    subst_rationalWordProduct,subst_jetMul,subst_wordLength,pw]
  exact cleared_word_product_at hp ht hx hy hj

#print axioms rational_word_product_at
#print axioms cleared_word_product_at
#print axioms cleared_word_product

end LeanProofs.IPRA.Algebra.FiniteSeries
