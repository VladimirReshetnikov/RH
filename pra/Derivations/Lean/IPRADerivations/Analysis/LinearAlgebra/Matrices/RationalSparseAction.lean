import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSparseIsometry

/-! # Assemble a matrix with one designated block per block column

At the row-major address `N*i+j`, division by `N` recovers both
block indices. Return block `V[j]` if the row matches the tag of
column `j` and the zero matrix elsewhere. Tags need not be distinct
or in range for the readout laws.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.MixedRadix (pos_of_lt)
open RationalBlockSchur (blk subst_blk)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalGrid (assemble subst_assemble)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j N : PTm n}

private def sparseBody : PTm 2 :=
  let tags := fstT (fstT (var 1))
  let V := sndT (fstT (var 1))
  let m := fstT (sndT (var 1))
  let N := sndT (sndT (var 1))
  let j := rem (var 0) N
  condVal (isEq (quo (var 0) N) (entry tags j)) (entry V j) (zeroMat m m)

def sparseAction (tags V m N : PTm n) :=
  assemble sparseBody N m (pairT (pairT tags V) (pairT m N))

ipra_subst sparseAction [subst_assemble]

private theorem body_at (tags V m N k : PTm n) :
    Γ ⊢[PRAAx] inst2 sparseBody k (pairT (pairT tags V) (pairT m N)) ≐
      condVal (isEq (quo k N) (entry tags (rem k N))) (entry V (rem k N)) (zeroMat m m) := by
  ipra_eval [sparseBody,subst_condVal,subst_isEq,subst_entry,subst_zeroMat,quo,rem]

private theorem sparse_read (tags V m : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (sparseAction tags V m N) i j m)
      (condVal (isEq i (entry tags j)) (entry V j) (zeroMat m m)) m m := by
  have qr := div_mod_unique_at (pos_of_lt hj) (.eqRefl (N*i+j)) hj
  refine matEq_congr (.eqRefl _) ((body_at tags V m N (N*i+j)).eqTrans ?_)
    (.eqRefl _) (.eqRefl _) (RationalGrid.read sparseBody _ m hi hj)
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_condVal,subst_isEq,subst_entry]

theorem sparse_block (tags V m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (eq : Γ ⊢[PRAAx] i ≐ entry tags j) :
    Γ ⊢[PRAAx] matEq (blk (sparseAction tags V m N) i j m) (entry V j) m m :=
  matEq_congr (.eqRefl _) (condVal_one (isEq_of_eq eq)) (.eqRefl _) (.eqRefl _)
    (sparse_read tags V m hi hj)

theorem sparse_off (tags V m : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] offColumn (sparseAction tags V m N) m N (entry tags j) j := by
  unfold offColumn
  ipra_enter [hi,ne] with [hj] using [subst_sparseAction,subst_entry,subst_matEq,subst_blk,subst_zeroMat]
  exact matEq_congr (.eqRefl _) (condVal_zero (isEq_of_ne ne)) (.eqRefl _) (.eqRefl _)
    (sparse_read _ _ _ hi hj)

#print axioms sparse_block
#print axioms sparse_off

end LeanProofs.IPRA.Analysis.RationalBlockProjection
