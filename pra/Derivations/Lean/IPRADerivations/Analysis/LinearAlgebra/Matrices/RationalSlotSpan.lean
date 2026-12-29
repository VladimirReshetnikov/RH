import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpanComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotComplement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorComplementTest

/-! # From single-slot cancellations to a row-span witness

Reorder each column difference as a row in tensor order at the first
prime. If it kills every marked slot, the complementary tensor power
fixes it. The remaining permutations in the test undo the reordering,
so the very same row supplies the coefficients in the original order. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd_comm matAdd_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel)
open RationalMatrixTranspose (transpose_matMul transpose_congr_matEq transpose_transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y l : PTm n}

theorem RationalMatrixAlgebra.differByRows_of_transpose {S L k N : PTm n}
    (e : Γ ⊢[PRAAx] matEq (matMul L S l k N) (transpose (matSub X Y N l) N l) l N) :
    Γ ⊢[PRAAx] differByRows S X Y (transpose L l k) k N l := by
  have h := matEq_trans (matEq_symm (transpose_transpose (matSub X Y N l) N l))
    (matEq_trans (transpose_congr_matEq (matEq_symm e)) (transpose_matMul L S l k N))
  exact ipra_chain matEq_trans [matEq_symm (matAdd_sub_cancel X Y N l),
    matAdd_comm _ _ _ _, matAdd_congr_matEq (matEq_refl Y N l) h]

namespace RationalProjectedEnergy.Regular

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total args toProduct ofProduct total_product permutes_product)
open RationalIndependentColumns (complement)
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq matKron_id)
open RationalPermutationMatrix (matrix subst_matrix mul_inverse)
open RationalTensorPower (power killsSlots fixed_of_killsSlots)

variable {q p d f C : PTm n}

/-- Permutation on the right of a row in simultaneous order. -/
def leftSlotOrder (q p d f : PTm n) :=
  let A := Tuple.total q d f
  let B := Tuple.total p d f
  let N := total q p d f
  let H := matrix Tuple.toPower A (Tuple.args q d f)
  matMul (matrix toProduct N (args q p d f)) (matKron H (identityMat B) A A B B) N N N

def undoLeftSlotOrder (q p d f : PTm n) :=
  liftLeftTest q p d f (matrix Tuple.ofPower (Tuple.total q d f) (Tuple.args q d f))

def leftSlotRows (q p d f X Y l : PTm n) :=
  let N := total q p d f
  matMul (transpose (matSub X Y N l) N l) (leftSlotOrder q p d f) l N N

def leftSlotWitness (q p d f X Y l : PTm n) :=
  transpose (leftSlotRows q p d f X Y l) l (total q p d f)

ipra_subst leftSlotOrder [subst_matMul,subst_matKron,subst_identityMat,subst_matrix,
  Tuple.subst_total,Tuple.subst_args,Simultaneous.subst_total,Simultaneous.subst_args]
ipra_subst undoLeftSlotOrder [subst_liftLeftTest,subst_matrix,Tuple.subst_total,Tuple.subst_args]
ipra_subst leftSlotRows [subst_matMul,subst_transpose,subst_matSub,subst_leftSlotOrder,
  Simultaneous.subst_total]
ipra_subst leftSlotWitness [subst_transpose,subst_leftSlotRows,Simultaneous.subst_total]

private theorem extend_product {A B N H J K : PTm n} (size : Γ ⊢[PRAAx] N ≐ A*B)
    (e : Γ ⊢[PRAAx] matEq (matMul H J A A A) K A A) :
    let I := identityMat B
    Γ ⊢[PRAAx] matEq (matMul (matKron H I A A B B) (matKron J I A A B B) N N N)
      (matKron K I A A B B) N N := by
  intro I
  ipra_rw [size] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_matKron H I J I A A A B B B)
    (matKron_congr_matEq e (matMul_id_left I B B))

theorem leftSlotOrder_inverse (d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    Γ ⊢[PRAAx] matEq (matMul (leftSlotOrder q p d f) (undoLeftSlotOrder q p d f) N N N)
      (identityMat N) N N := by
  intro N
  let A := Tuple.total q d f
  let B := Tuple.total p d f
  let P := matrix toProduct N (args q p d f)
  let Q := matrix ofProduct N (args q p d f)
  let H := matKron (matrix Tuple.toPower A (Tuple.args q d f)) (identityMat B) A A B B
  have size : Γ ⊢[PRAAx] N ≐ A*B := total_product d f hq hp
  have perm := Tuple.permutes_power d f hq
  have joint := permutes_product d f hq hp
  have unit : Γ ⊢[PRAAx] matEq (matKron (identityMat A) (identityMat B) A A B B)
      (identityMat N) N N := by
    ipra_rw [size] using [subst_matEq,subst_identityMat]
    exact matKron_id A B
  have back := matEq_trans (extend_product size (mul_inverse perm.andE₁ perm.andE₂.andE₂.andE₁)) unit
  exact ipra_chain matEq_trans [matMul_assoc P H (undoLeftSlotOrder q p d f) N N N N,
    matMul_congr_right P N N N (matMul_inverse_pair_left Q N back),
    mul_inverse joint.andE₁ joint.andE₂.andE₂.andE₁]

theorem liftLeft_complement_factor (C d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let m := Tuple.total q d one
    let A := Tuple.total q d f
    let B := Tuple.total p d f
    let N := total q p d f
    let K := matKron (power (complement C m) m f) (identityMat B) A A B B
    Γ ⊢[PRAAx] matEq (liftLeftTest q p d f (complementTest q d f C))
      (matMul K (undoLeftSlotOrder q p d f) N N N) N N := by
  intro m A B N K
  let H := power (complement C m) m f
  let J := matrix Tuple.ofPower A (Tuple.args q d f)
  have e := extend_product (total_product d f hq hp) (matEq_refl (matMul H J A A A) A A)
  exact matEq_symm (matMul_replace_left (matrix ofProduct N (args q p d f)) N e)

private theorem fixed_left {L : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] killsSlots L C l (Tuple.total q d one) f (Tuple.total p d f)) :
    let m := Tuple.total q d one
    let A := Tuple.total q d f
    let B := Tuple.total p d f
    let N := total q p d f
    let K := matKron (power (complement C m) m f) (identityMat B) A A B B
    Γ ⊢[PRAAx] matEq (matMul L K l N N) L l N := by
  dsimp only
  ipra_rw [total_product d f hq hp,Tuple.total_power d f hq] using [subst_matEq,subst_matMul,subst_matKron]
  exact fixed_of_killsSlots h

theorem leftSlotRows_apply (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] killsSlots (leftSlotRows q p d f X Y l) C l (Tuple.total q d one) f
      (Tuple.total p d f)) :
    let N := total q p d f
    let S := liftLeftTest q p d f (complementTest q d f C)
    Γ ⊢[PRAAx] matEq (matMul (leftSlotRows q p d f X Y l) S l N N)
      (transpose (matSub X Y N l) N l) l N := by
  intro N S
  exact ipra_chain matEq_trans [
    matMul_congr_right (leftSlotRows q p d f X Y l) l N N (liftLeft_complement_factor C d f hq hp),
    matMul_replace_left (undoLeftSlotOrder q p d f) N (fixed_left hq hp h),
    matMul_inverse_pair_right (transpose (matSub X Y N l) N l) l (leftSlotOrder_inverse d f hq hp)]

theorem differByRows_of_killsSlots (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] killsSlots (leftSlotRows q p d f X Y l) C l (Tuple.total q d one) f
      (Tuple.total p d f)) :
    let N := total q p d f
    let S := liftLeftTest q p d f (complementTest q d f C)
    Γ ⊢[PRAAx] differByRows S X Y (leftSlotWitness q p d f X Y l) N N l :=
  differByRows_of_transpose (leftSlotRows_apply hq hp h)

#print axioms leftSlotOrder_inverse
#print axioms liftLeft_complement_factor
#print axioms leftSlotRows_apply
#print axioms differByRows_of_killsSlots

end RationalProjectedEnergy.Regular

end LeanProofs.IPRA.Analysis
