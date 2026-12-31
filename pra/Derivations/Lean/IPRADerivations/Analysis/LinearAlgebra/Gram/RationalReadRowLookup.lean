import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorRowLookup
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices

/-! # Detecting congruence by repeated single-row evaluations

The same row tests each of m successive blocks. A left inverse for
the original row table suffices at every multiplicity and precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq nextRow_matKron)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalDefect (integralRect_subMat matEq_subMat)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt subst_modAt eqAt leftAt congrAt nextRow_mul
  tensorTests tensorTestRow tensor_left_inverse modAt_of_tensor_rows)
open RationalOrthogonalBasis (subMat_full)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A R L a m h X Y d i j : PTm n}

def readRowTests (p k m h A a X Y d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift a) ⟶
    let W := readRow (Syn.shift m) (Syn.shift h) (nextRow (Syn.shift A) (var 0) (Syn.shift h))
    let u := Syn.shift m * Syn.shift h
    modAt (Syn.shift p) (Syn.shift k) (matMul W (Syn.shift X) (Syn.shift m) u (Syn.shift d))
      (matMul W (Syn.shift Y) (Syn.shift m) u (Syn.shift d)) (Syn.shift m) (Syn.shift d))

ipra_subst readRowTests [subst_modAt,subst_matMul,subst_readRow,subst_nextRow]

theorem readRowTests_at (tests : Γ ⊢[PRAAx] readRowTests p k m h A a X Y d)
    (hj : Γ ⊢[PRAAx] lt j a) :
    let W := readRow m h (nextRow A j h)
    Γ ⊢[PRAAx] modAt p k (matMul W X m (m*h) d) (matMul W Y m (m*h) d) m d := by
  dsimp only
  ipra_elim tests at j with [hj] using [readRowTests,subst_modAt,subst_matMul,subst_readRow,subst_nextRow]

theorem nextRow_readRow (L h : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] matEq (nextRow (readRow m h L) i (m*h))
      (matKron (nextRow (identityMat m) i m) L one m one h) one (m*h) := by
  have e := nextRow_matKron (identityMat m) L m h hi (Order.zero_lt_one (Γ := Γ))
  ipra_rw [add_zero (i*one),Common.mul_one_right i] at e using [subst_matEq,subst_nextRow]
  have f := matKron_congr_matEq (matEq_refl (Γ := Γ) (nextRow (identityMat m) i m) one m)
    (subMat_full L one h)
  ipra_rw [one_mul one] at f using [subst_matEq]
  exact matEq_trans e f

theorem readRow_component (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i m)
    (read : Γ ⊢[PRAAx] modAt p k (matMul (readRow m h L) X m (m*h) d)
      (matMul (readRow m h L) Y m (m*h) d) m d) :
    let T := matKron (nextRow (identityMat m) i m) L one m one h
    Γ ⊢[PRAAx] modAt p k (matMul T X one (m*h) d) (matMul T Y one (m*h) d) one d := by
  intro T
  let I := identityMat m
  let U := nextRow I i m
  let W := readRow m h L
  have fit : Γ ⊢[PRAAx] le (i+one) m := le_congr (succ_eq_add_one i) (.eqRefl _) hi
  have iu : Γ ⊢[PRAAx] integralRect p U one m := integralRect_subMat _ _ _ _ _ _ _ _ fit
    (Order.le_of_eq (zero_add m)) (integralRect_identityMat p m hp)
  have row : Γ ⊢[PRAAx] matEq (matMul U W one m (m*h)) T one (m*h) :=
    ipra_chain matEq_trans [nextRow_mul I W m (m*h) hi,
      matEq_subMat fit (Order.le_of_eq (zero_add (m*h))) (matMul_id_left W m (m*h)),
      nextRow_readRow L h hi]
  have e (Z : PTm n) := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) U W Z one m (m*h) d))
    (matMul_congr_left Z one (m*h) d row)
  exact congrAt hp (leftAt hp iu read) (matEq_symm (e X)) (e Y)

theorem tensorTests_of_readRows (hp : Γ ⊢[PRAAx] prime p)
    (tests : Γ ⊢[PRAAx] readRowTests p k m h A a X Y d) :
    Γ ⊢[PRAAx] tensorTests p k (identityMat m) A m m a h X Y d := by
  unfold tensorTests tensorTestRow
  ipra_enter [hi,hj] with [hp,tests] using [subst_prime,subst_readRowTests,subst_modAt,subst_matMul,
    subst_matKron,subst_identityMat,subst_nextRow]
  exact readRow_component hp hi (readRowTests_at tests hj)

theorem modAt_of_readRows (hp : Γ ⊢[PRAAx] prime p) (ir : Γ ⊢[PRAAx] integralRect p R h a)
    (inv : Γ ⊢[PRAAx] matEq (matMul R A h a h) (identityMat h) h h)
    (tests : Γ ⊢[PRAAx] readRowTests p k m h A a X Y d) :
    Γ ⊢[PRAAx] modAt p k X Y (m*h) d := by
  have left := tensor_left_inverse hp (integralRect_identityMat p m hp) ir
    (matMul_id_left (identityMat m) m m) inv
  exact modAt_of_tensor_rows hp left.andE₁ (eqAt hp left.andE₂) (tensorTests_of_readRows hp tests)

#print axioms subst_readRowTests
#print axioms readRowTests_at
#print axioms nextRow_readRow
#print axioms readRow_component
#print axioms tensorTests_of_readRows
#print axioms modAt_of_readRows

end LeanProofs.IPRA.Analysis.RationalSplitColumn
