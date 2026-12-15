import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Gaussian
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank
import IPRADerivations.Foundations.BoundedSyntax

/-! # Prime-power divisibility of rectangular Gaussian rational matrices

The bounded bit tests all entries. For a product of two rectangular
matrices the exponents of the two factors add. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matDivisibleRow (p k A N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    qDivisible (Syn.shift p) (Syn.shift k) (cell (Syn.shift A) (Syn.shift i) (var 0)))

def matDivisible (p k A M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    matDivisibleRow (Syn.shift p) (Syn.shift k) (Syn.shift A) (Syn.shift N) (var 0))

def matIntegral (p A M N : PTm n) : Fm PTm n := matDivisible p zero A M N

ipra_subst matDivisibleRow [Syn.subst_shift, Syn.shift_subst, subst_qDivisible, subst_cell]
ipra_subst matDivisible [Syn.subst_shift, Syn.shift_subst, subst_matDivisibleRow]
ipra_subst matIntegral [subst_matDivisible, PTm.subst_zero]

private def sDivisibleB {m : ℕ} (p k x : PTm m) : BFm m :=
  .and (.not (.eq (rem (denominatorOf x) p) zero))
    (.eq (rem (zabs (numeratorOf x)) (pw p k)) zero)

private def qDivisibleB {m : ℕ} (p k q : PTm m) : BFm m :=
  .and (sDivisibleB p k (fstT q)) (sDivisibleB p k (sndT q))

def matDivisibleSyntax (p k A M N : PTm n) : BFm n :=
  .all M (.all (Syn.shift N)
    (qDivisibleB (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift k))
      (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))))

def matDivisibleBit (p k A M N : PTm n) : PTm n :=
  bit (matDivisibleSyntax (var 0) (var 1) (var 2) (var 3) (var 4)) ![p, k, A, M, N]

@[simp] theorem subst_matDivisibleBit {l : ℕ} (σ : Fin n → PTm l) (p k A M N : PTm n) :
    Syn.subst σ (matDivisibleBit p k A M N) =
      matDivisibleBit (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ A)
        (Syn.subst σ M) (Syn.subst σ N) := by
  simpa only [matDivisibleBit, bit_subst] using by
    congr 1; ext i; fin_cases i <;> rfl

private theorem matDivisible_bit_iff (p k A M N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (matDivisibleBit p k A M N ≐ one) (matDivisible p k A M N) := by
  have r := bounded_reflection (Γ := Γ)
    (matDivisibleSyntax (var 0) (var 1) (var 2) (var 3) (var 4)) ![p, k, A, M, N]
  simpa only [matDivisibleBit, matDivisibleSyntax, qDivisibleB, sDivisibleB, formula,
    matDivisible, matDivisibleRow, qDivisible, sDivisible, integral, dvd, rem,
    Fm.subst_all, Fm.subst_imp, Fm.subst_and, subst_neg, Fm.subst_eq, subst_lt, subst_ap2,
    subst_fstT, subst_sndT, subst_denominatorOf, Foundations.GapDecision.subst_zabs,
    subst_numeratorOf, subst_cell, Syn.subst_var, PTm.subst_zero, Syn.up_zero, Syn.up_succ,
    Syn.up_one, Syn.shift_var, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] using r

theorem matDivisible_of_bit {p k A M N : PTm n}
    (h : Γ ⊢[PRAAx] matDivisibleBit p k A M N ≐ one) :
    Γ ⊢[PRAAx] matDivisible p k A M N :=
  (matDivisible_bit_iff p k A M N).iffMp h

theorem bit_of_matDivisible {p k A M N : PTm n}
    (h : Γ ⊢[PRAAx] matDivisible p k A M N) :
    Γ ⊢[PRAAx] matDivisibleBit p k A M N ≐ one :=
  (matDivisible_bit_iff p k A M N).iffMpr h

theorem matDivisible_at {p k A M N i j : PTm n}
    (h : Γ ⊢[PRAAx] matDivisible p k A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] qDivisible p k (cell A i j) := by
  have r : Γ ⊢[PRAAx] matDivisibleRow p k A N i := by
    ipra_elim h at i with [hi] using [matDivisible, subst_matDivisibleRow]
  ipra_elim r at j with [hj] using [matDivisibleRow, subst_qDivisible, subst_cell]

theorem matDivisible_congr_exp {p j k A M N : PTm n} (hk : Γ ⊢[PRAAx] j ≐ k)
    (h : Γ ⊢[PRAAx] matDivisible p j A M N) : Γ ⊢[PRAAx] matDivisible p k A M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hk, h] using [subst_matDivisible]
  exact qDivisible_congr_exp _ _ hk (matDivisible_at h hi hj)

theorem matDivisible_congr_prime {p p' k A M N : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p')
    (h : Γ ⊢[PRAAx] matDivisible p k A M N) : Γ ⊢[PRAAx] matDivisible p' k A M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, h] using [subst_matDivisible]
  exact qDivisible_congr_prime _ _ hp (matDivisible_at h hi hj)

theorem matDivisible_mono {p j k A M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hjk : Γ ⊢[PRAAx] le j k) (h : Γ ⊢[PRAAx] matDivisible p k A M N) :
    Γ ⊢[PRAAx] matDivisible p j A M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, hjk, h] using [subst_prime, subst_le, subst_matDivisible]
  exact qDivisible_mono hp hjk (matDivisible_at h hi hj)

theorem matIntegral_of_divisible {p k A M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matDivisible p k A M N) :
    Γ ⊢[PRAAx] matIntegral p A M N :=
  matDivisible_mono hp (zero_le k) h

theorem matDivisible_rightMap {p j k A B M K N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matDivisible p j A M K)
    (hb : Γ ⊢[PRAAx] matDivisible p k B K N) :
    Γ ⊢[PRAAx] matDivisible p (j + k) (rightMap A B M K N) M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, ha, hb] using [subst_prime, subst_matDivisible, subst_rightMap]
  refine qDivisible_congr _ _ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm ?_
  refine qDivisible_sum _ _ _ hp ?_
  unfold qDivisibleTerms
  ipra_enter [ht] with [hp, ha, hb, hi, hj]
    using [subst_prime, subst_matDivisible, subst_scalarData, subst_cell]
  exact qDivisible_congr _ _ (scalar_body_at _ _ _ _ _).eqSymm
    (qDivisible_qmul hp (matDivisible_at ha hi ht) (matDivisible_at hb ht hj))

theorem matIntegral_rightMap {p A B M K N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matIntegral p A M K) (hb : Γ ⊢[PRAAx] matIntegral p B K N) :
    Γ ⊢[PRAAx] matIntegral p (rightMap A B M K N) M N :=
  matDivisible_congr_exp (add_zero zero) (matDivisible_rightMap hp ha hb)

#print axioms subst_matDivisibleBit
#print axioms matDivisible_of_bit
#print axioms bit_of_matDivisible
#print axioms matDivisible_at
#print axioms matDivisible_congr_exp
#print axioms matDivisible_congr_prime
#print axioms matDivisible_mono
#print axioms matIntegral_of_divisible
#print axioms matDivisible_rightMap
#print axioms matIntegral_rightMap

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
