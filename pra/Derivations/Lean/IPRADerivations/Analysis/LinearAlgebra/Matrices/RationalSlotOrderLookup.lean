import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTensor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotSpan

/-! # Reading a trace difference in left tensor order

Undo the tensor numbering on the first tuple while leaving the second
tuple unchanged. Then recover the simultaneous rank of the pair. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalPermutationSum (range_at inverseLaw subst_inverseLaw inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalPermutationSum

variable {p q : PTm 2} {M N z : PTm n}

theorem blocks_inverse (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] inverseLaw p q M z) :
    Γ ⊢[PRAAx] inverseLaw (permuteBlocks p) (permuteBlocks q) (M*N) (pairT N z) := by
  unfold inverseLaw
  ipra_enter [hi] with [hn,h] using [subst_inverseLaw,subst_inst2]
  ipra_scope i sh Δ shifting [N,z]
  have pos := Common.pos_of_one_le hn
  have hi' := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  have parts := div_mod_at (x := i) pos
  have qr := BlockSum.qr_block (i := inst2 p (quo i N') z') pos parts.andE₂
  ipra_rw [permuteBlocks_at p,permuteBlocks_at q] using [subst_inst2]
  have back := (congrInst2 q qr.andE₁ (.eqRefl z')).eqTrans (inverse_at _ _ _ _ _ h hi')
  exact (congrAdd ((congrMul back (.eqRefl _)).eqTrans (mul_comm _ _)) qr.andE₂).eqTrans
    parts.andE₁.eqSymm

theorem blocks_permutes (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] permutes p q M z) :
    Γ ⊢[PRAAx] permutes (permuteBlocks p) (permuteBlocks q) (M*N) (pairT N z) :=
  .andI (blocks_range hn h.andE₁) (.andI (blocks_range hn h.andE₂.andE₁)
    (.andI (blocks_inverse hn h.andE₂.andE₂.andE₁) (blocks_inverse hn h.andE₂.andE₂.andE₂)))

#print axioms blocks_inverse
#print axioms blocks_permutes

end RationalPermutationSum

namespace RationalProjectedEnergy.Regular

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total args toProduct ofProduct total_product permutes_product)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalPermutationMatrix (matrix subst_matrix kron_blocks mul_right_at)
open RationalPermutationSum (permuteBlocks permutes subst_permutes blocks_permutes)

variable {q p d f i j l X Y : PTm n}

def leftSlotIndex (q p d f j : PTm n) :=
  let z := pairT (Tuple.total p d f) (Tuple.args q d f)
  inst2 ofProduct (inst2 (permuteBlocks Tuple.ofPower) j z) (args q p d f)

ipra_subst leftSlotIndex [subst_inst2,subst_pairT,Tuple.subst_total,Tuple.subst_args,
  Simultaneous.subst_args]

private theorem slot_blocks (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] permutes (permuteBlocks Tuple.toPower) (permuteBlocks Tuple.ofPower)
      (total q p d f) (pairT (Tuple.total p d f) (Tuple.args q d f)) := by
  ipra_rw [total_product d f hq hp] using [subst_permutes]
  exact blocks_permutes (Tuple.total_pos d f hp) (Tuple.permutes_power d f hq)

theorem leftSlotIndex_lt (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    Γ ⊢[PRAAx] lt (leftSlotIndex q p d f j) (total q p d f) :=
  range_at _ _ _ _ (permutes_product d f hq hp).andE₂.andE₁
    (range_at _ _ _ _ (slot_blocks d f hq hp).andE₂.andE₁ hj)

theorem leftSlotRows_at (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    Γ ⊢[PRAAx] rationalEq (cell (leftSlotRows q p d f X Y l) i j)
      (cell (matSub X Y (total q p d f) l) (leftSlotIndex q p d f j) i) := by
  let N := total q p d f
  let A := Tuple.total q d f
  let B := Tuple.total p d f
  let E := transpose (matSub X Y N l) N l
  let P := matrix toProduct N (args q p d f)
  let H := matKron (matrix Tuple.toPower A (Tuple.args q d f)) (identityMat B) A A B B
  have k := kron_blocks (Tuple.total_pos d f hp) (Tuple.permutes_power d f hq).andE₁
  ipra_rw [(total_product d f hq hp).eqSymm] at k using [subst_matEq,subst_matrix]
  have e := matEq_trans (matEq_symm (matMul_assoc E P H l N N N))
    (matMul_congr_right (matMul E P l N N) l N N k)
  have perm := slot_blocks d f hq hp
  have bound := range_at _ _ _ _ perm.andE₂.andE₁ hj
  exact ipra_chain rationalEq_trans [matEq_at e hi hj,
    mul_right_at (matMul E P l N N) perm hi hj,
    mul_right_at E (permutes_product d f hq hp) hi bound,
    rationalEq_of_eq (transpose_lookup _ _ _ _ _ hi (leftSlotIndex_lt hq hp hj))]

#print axioms leftSlotIndex_lt
#print axioms leftSlotRows_at

end RationalProjectedEnergy.Regular
end LeanProofs.IPRA.Analysis
