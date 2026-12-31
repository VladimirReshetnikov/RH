import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndividualRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Core.OffsetOrder

/-! # Detecting congruence by pairs of rows

A tensor product of two testing matrices has one test for each pair of
rows. An integral left inverse modulo p recovers congruence of the tested
matrices at any precision, even if they have denominators at p. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalInnerInverse (nextRow_entry)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalModuleLength (subst_peDivRect)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m a r b i j c t : PTm n}

namespace RationalKroneckerProduct

private theorem row_entry (A B : PTm n) (ht : Γ ⊢[PRAAx] lt t (m*r))
    (hc : Γ ⊢[PRAAx] lt c (a*b)) :
    Γ ⊢[PRAAx] cell (nextRow (matKron A B m a r b) t (a*b)) zero c ≐
      cell (matKron (nextRow A (quo t r) a) (nextRow B (rem t r) b) one a one b) zero c := by
  have z : Γ ⊢[PRAAx] lt zero (one*one) := Common.one_le_mul _ _ (le_refl one) (le_refl one)
  refine (nextRow_entry _ _ hc).eqTrans ((matKron_at _ _ _ _ _ _ _ _ ht hc).eqTrans
    (Prf.eqTrans ?_ (matKron_at _ _ _ _ _ _ _ _ z hc).eqSymm))
  apply multiply_congr
  · ipra_rw [quo_zero one] using [subst_cell]
    exact (nextRow_entry _ _ (kron_quo_lt hc)).eqSymm
  · ipra_rw [rem_zero one] using [subst_cell]
    exact (nextRow_entry _ _ (div_mod_at (x := c) (lt_factor_right hc)).andE₂).eqSymm

theorem nextRow_matKron_at (A B a b : PTm n) (ht : Γ ⊢[PRAAx] lt t (m*r)) :
    Γ ⊢[PRAAx] matEq (nextRow (matKron A B m a r b) t (a*b))
      (matKron (nextRow A (quo t r) a) (nextRow B (rem t r) b) one a one b) one (a*b) := by
  unfold matEq matEqRow
  ipra_enter [hu,hc] with [ht] using [subst_cell,subst_rationalEq,subst_nextRow,subst_matKron,
    subst_ap2]
  ipra_rw [Order.eq_zero_of_lt_one hu] using [subst_cell,subst_rationalEq]
  exact rationalEq_of_eq (row_entry _ _ ht hc)

theorem nextRow_matKron (A B a b : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] matEq (nextRow (matKron A B m a r b) (i*r+j) (a*b))
      (matKron (nextRow A i a) (nextRow B j b) one a one b) one (a*b) := by
  have idx := div_mod_unique_at (Common.pos_of_one_le (lt_of_le_of_lt (zero_le j) hj))
    (congrAdd (mul_comm i r) (.eqRefl j)) hj
  have hit := lt_congr (congrAdd (mul_comm r i) (.eqRefl j)) (.eqRefl _) (kron_lt_mul hi hj)
  have row := nextRow_matKron_at A B a b hit
  ipra_rw [idx.andE₁,idx.andE₂] at row using [subst_matEq,subst_matKron,subst_nextRow]
  exact row

#print axioms nextRow_matKron_at
#print axioms nextRow_matKron

end RationalKroneckerProduct

namespace RationalMatrixValuation

open RationalKroneckerProduct (matKron subst_matKron nextRow_matKron_at kron_quo_lt lt_factor_right
  matMul_matKron matKron_congr_matEq matKron_id integralRect_matKron)

variable {p k A B X Y d R S : PTm n}

def tensorTestRow (p k A B a r b X Y d i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    let L := matKron (nextRow (Syn.shift A) (Syn.shift i) (Syn.shift a))
      (nextRow (Syn.shift B) (var 0) (Syn.shift b)) one (Syn.shift a) one (Syn.shift b)
    let u := Syn.shift a * Syn.shift b
    modAt (Syn.shift p) (Syn.shift k) (matMul L (Syn.shift X) one u (Syn.shift d))
      (matMul L (Syn.shift Y) one u (Syn.shift d)) one (Syn.shift d))

def tensorTests (p k A B m a r b X Y d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ tensorTestRow (Syn.shift p) (Syn.shift k)
    (Syn.shift A) (Syn.shift B) (Syn.shift a) (Syn.shift r) (Syn.shift b)
    (Syn.shift X) (Syn.shift Y) (Syn.shift d) (var 0))

ipra_subst tensorTestRow [subst_modAt,subst_matMul,subst_matKron,subst_nextRow]
ipra_subst tensorTests [subst_tensorTestRow]

theorem tensorTests_at (tests : Γ ⊢[PRAAx] tensorTests p k A B m a r b X Y d)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    let L := matKron (nextRow A i a) (nextRow B j b) one a one b
    Γ ⊢[PRAAx] modAt p k (matMul L X one (a*b) d) (matMul L Y one (a*b) d) one d := by
  dsimp only
  ipra_elim tests at i with [hi] using [tensorTests,subst_tensorTestRow]
    at j with [hj] using [tensorTestRow,subst_modAt,subst_matMul,subst_matKron,subst_nextRow]

theorem tensor_rows_divisible (hp : Γ ⊢[PRAAx] prime p)
    (tests : Γ ⊢[PRAAx] tensorTests p k A B m a r b X Y d) :
    Γ ⊢[PRAAx] rowsDivisible p k (matKron A B m a r b) (matSub X Y (a*b) d) (m*r) (a*b) d := by
  unfold rowsDivisible
  ipra_enter [ht] with [hp,tests] using [subst_prime,subst_tensorTests,subst_peDivRect,
    subst_matMul,subst_nextRow,subst_matKron,subst_matSub]
  ipra_scope w _ _ shifting [A,B,a,b]
  have row := nextRow_matKron_at A' B' a' b' ht
  have test := tensorTests_at tests (kron_quo_lt ht) (div_mod_at (x := w) (lt_factor_right ht)).andE₂
  exact divide_integral hp (of_equal hp (matEq_trans (matMul_congr_left _ _ _ _ row)
    (matMul_sub_right _ _ _ _ _ _)) test)

theorem tensor_mul_modAt (hp : Γ ⊢[PRAAx] prime p)
    (tests : Γ ⊢[PRAAx] tensorTests p k A B m a r b X Y d) :
    let H := matKron A B m a r b
    Γ ⊢[PRAAx] modAt p k (matMul H X (m*r) (a*b) d) (matMul H Y (m*r) (a*b) d) (m*r) d :=
  of_equal hp (matEq_symm (matMul_sub_right _ _ _ _ _ _))
    (bound_of_divisible hp (divisible_of_rows hp (tensor_rows_divisible hp tests)))

theorem modAt_of_tensor_rows (hp : Γ ⊢[PRAAx] prime p)
    (ir : Γ ⊢[PRAAx] integralRect p R (a*b) (m*r))
    (inv : Γ ⊢[PRAAx] modAt p one (matMul R (matKron A B m a r b) (a*b) (m*r) (a*b))
      (identityMat (a*b)) (a*b) (a*b))
    (tests : Γ ⊢[PRAAx] tensorTests p k A B m a r b X Y d) :
    Γ ⊢[PRAAx] modAt p k X Y (a*b) d :=
  bound_of_divisible hp (separate_rows hp ir inv (tensor_rows_divisible hp tests))

theorem tensor_left_inverse (hp : Γ ⊢[PRAAx] prime p)
    (ir : Γ ⊢[PRAAx] integralRect p R a m) (is' : Γ ⊢[PRAAx] integralRect p S b r)
    (ra : Γ ⊢[PRAAx] matEq (matMul R A a m a) (identityMat a) a a)
    (sb : Γ ⊢[PRAAx] matEq (matMul S B b r b) (identityMat b) b b) :
    let T := matKron R S a m b r
    Γ ⊢[PRAAx] integralRect p T (a*b) (m*r) ⋏
      matEq (matMul T (matKron A B m a r b) (a*b) (m*r) (a*b)) (identityMat (a*b)) (a*b) (a*b) :=
  .andI (integralRect_matKron _ _ _ _ _ _ _ hp ir is')
    (matEq_trans (matMul_matKron R S A B a m a b r b)
      (matEq_trans (matKron_congr_matEq ra sb) (matKron_id a b)))

#print axioms subst_tensorTestRow
#print axioms subst_tensorTests
#print axioms tensorTests_at
#print axioms tensor_rows_divisible
#print axioms tensor_mul_modAt
#print axioms modAt_of_tensor_rows
#print axioms tensor_left_inverse

end RationalMatrixValuation
end LeanProofs.IPRA.Analysis
