import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricFactorization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountProduct
import IPRADerivations.Combinatorics.FiniteBijection
import IPRADerivations.Core.BlockSum

/-! # Symmetry from reversing decorated moves

A move a has B possible decorations. Only codes a·B + k accepted by
a predicate P contribute to the count. Reversal matches the accepted
codes in the two directions, even when the numbers of moves and the
decoration bounds differ. No regularity of the individual counts is
required. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.BlockSum (blk_at block_sum)
open LeanProofs.IPRA.Combinatorics.FiniteBijection (mapsAll retAll' subst_mapsAll subst_retAll'
  finite_bijection)
open LeanProofs.IPRA.Signum (sg)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalInnerInverse (nextRow_entry)
open RationalLevelPrefix (nextRow)
open RationalRowSampling (ones)
open RationalSignedInteger (natCode natCode_congr)
open RationalSymmetricFactorization (symmetric symmetricRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f d h y b P Q F G : PTm 2}
  {E Z W H J B D r K i j x u z : PTm n}

/-- The count for each move is the number of accepted decorations in its block. -/
def decoratedColumn (f d P : PTm 2) (H B j x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    inst2 f (Syn.shift j) (inst2 d (var 0) (Syn.shift x)) ≐
      ap2 (sumF (offB (sg P))) (Syn.shift B) (pairT (var 0 * Syn.shift B) (Syn.shift z)))

ipra_subst decoratedColumn [Syn.shift_subst,Syn.subst_shift,subst_ap2,subst_pairT,subst_inst2]

theorem decoratedBlock {L : PTm 2} {a c : PTm n}
    (count : Γ ⊢[PRAAx] c ≐ ap2 (sumF (sg L)) B u)
    (agree : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift B) ⟶
      inst2 (sg L) (var 0) (Syn.shift u) ≐
        inst2 (sg P) (Syn.shift a * Syn.shift B + var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] c ≐ ap2 (sumF (offB (sg P))) B (pairT (a*B) z) := by
  refine count.eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hk] using [subst_pairT]
  exact (agree.allOpen.wk.impE hk).eqTrans (inst2_offB_pair _ _ _ _).eqSymm

theorem decoratedColumn.count (c : Γ ⊢[PRAAx] decoratedColumn f d P H B j x z) :
    Γ ⊢[PRAAx] ap2 (sumF (naturalRowsColumn f d)) H (pairT j x) ≐
      ap2 (sumF (sg P)) (H*B) z := by
  refine Prf.eqTrans ?_ (block_sum (sg P) H B z).eqSymm
  apply sum_congr_bounded
  ipra_enter [ha] using [subst_pairT]
  exact (naturalRowsColumn_at f d _ _ _).eqTrans
    ((c.allOpen.wk.impE ha).eqTrans (blk_at (sg P) _ _ _).eqSymm)

theorem decoratedColumn.entry (c : Γ ⊢[PRAAx] decoratedColumn f d P H B j x z)
    (hj : Γ ⊢[PRAAx] lt j r)
    (row : Γ ⊢[PRAAx] matEq (nextRow E i r)
      (matMul (ones H) (naturalRows f d H r x) one H r) one r) :
    Γ ⊢[PRAAx] rationalEq (cell E i j) (natCode (ap2 (sumF (sg P)) (H*B) z)) :=
  ipra_chain rationalEq_trans [rationalEq_of_eq (nextRow_entry E i hj).eqSymm,
    matEq_at row (zero_lt_succ zero) hj,
    rationalEq_of_eq ((ones_naturalRows_at f d H x hj).eqTrans (natCode_congr (decoratedColumn.count c)))]

def decoratedPair (f d P Q F G : PTm 2) (i j H J B D x u z : PTm n) :=
  decoratedColumn f d P H B j x z ⋏ decoratedColumn f d Q J D i u z ⋏
    mapsAll F P Q (H*B) (J*D) z ⋏ mapsAll G Q P (J*D) (H*B) z ⋏
    retAll' F G P (H*B) z ⋏ retAll' G F Q (J*D) z

ipra_subst decoratedPair [subst_decoratedColumn,subst_mapsAll,subst_retAll']

theorem decoratedPair.entries (p : Γ ⊢[PRAAx] decoratedPair f d P Q F G i j H J B D x u z)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r)
    (ci : Γ ⊢[PRAAx] normalizedCountRow f d E Z W i H r K x)
    (cj : Γ ⊢[PRAAx] normalizedCountRow f d E Z W j J r K u) :
    Γ ⊢[PRAAx] rationalEq (cell E i j) (cell E j i) := by
  ipra_obtain ⟨pij,pji,forward,backward,retF,retG⟩ := p
  have eq := finite_bijection F G P Q forward backward retF retG
  exact ipra_chain rationalEq_trans [decoratedColumn.entry pij hj ci.andE₂.andE₁,
    rationalEq_of_eq (natCode_congr eq),
    rationalEq_symm (decoratedColumn.entry pji hi cj.andE₂.andE₁)]

/-- The bound b depends on the ordered pair of vertices. The predicates
and reversing maps share the parameter ⟨i, ⟨j, z⟩⟩. -/
def reversibleRow (f d h y b P Q F G : PTm 2) (r i x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    let l := Syn.shift i
    let j := var 0
    let t := Syn.shift x
    let w := Syn.shift z
    decoratedPair f d P Q F G l j (inst2 h l t) (inst2 h j t)
      (inst2 b l (pairT j w)) (inst2 b j (pairT l w))
      (inst2 y l t) (inst2 y j t) (pairT l (pairT j w)))

def reversibleCounts (f d h y b P Q F G : PTm 2) (r x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    reversibleRow f d h y b P Q F G (Syn.shift r) (var 0) (Syn.shift x) (Syn.shift z))

ipra_subst reversibleRow [Syn.shift_subst,Syn.subst_shift,subst_decoratedPair,subst_inst2,subst_pairT]
ipra_subst reversibleCounts [Syn.shift_subst,Syn.subst_shift,subst_reversibleRow]

theorem reversibleCounts.pair (c : Γ ⊢[PRAAx] reversibleCounts f d h y b P Q F G r x z)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] decoratedPair f d P Q F G i j (inst2 h i x) (inst2 h j x)
      (inst2 b i (pairT j z)) (inst2 b j (pairT i z))
      (inst2 y i x) (inst2 y j x) (pairT i (pairT j z)) := by
  ipra_elim c at i with [hi] using [reversibleCounts,subst_reversibleRow]
    at j with [hj] using [reversibleRow,subst_decoratedPair,subst_inst2,subst_pairT]

theorem normalizedCounts.symmetric (c : Γ ⊢[PRAAx] normalizedCounts f d h y E Z W r r K x)
    (rev : Γ ⊢[PRAAx] reversibleCounts f d h y b P Q F G r x z) :
    Γ ⊢[PRAAx] symmetric E r := by
  unfold RationalSymmetricFactorization.symmetric symmetricRow
  ipra_enter [hi,hj] with [c,rev] using [subst_normalizedCounts,subst_reversibleCounts,
    subst_cell,subst_rationalEq]
  exact decoratedPair.entries (reversibleCounts.pair rev hi hj) hi hj
    (normalizedCounts.row c hi) (normalizedCounts.row c hj)

#print axioms decoratedBlock
#print axioms decoratedColumn.count
#print axioms decoratedColumn.entry
#print axioms decoratedPair.entries
#print axioms reversibleCounts.pair
#print axioms normalizedCounts.symmetric

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
