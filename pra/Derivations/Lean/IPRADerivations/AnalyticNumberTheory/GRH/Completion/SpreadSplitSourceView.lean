import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitViewChange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitConjugation

/-! Both matrices in the intertwining identity use the same
dual test. The original matrix is independent of the chosen
representative and is read without changing either axis. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)
open SpreadKrylov (dot subst_dot mixed_at row_at col_at fixedLast subst_fixedLast subst_args)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def source (p r k s d : PTm n) :=
  inst2 blockDual (quo d (pred p)) (blockPayload p r k s (chainForm p r k s))

def dualWord (p w : PTm n) :=
  inst2 blockDual (quo (fstT w) (pred p)) (sndT (sndT (sndT w)))

def dualTable : PTm 3 :=
  let z := var 2
  let p := fstT (fstT z)
  let N := sndT (fstT z)
  let t := sndT (sndT (sndT z))
  cell p N (dualWord p (sndT t)) (fstT t) (var 0) (var 1)

ipra_subst source [quo,subst_ap2]
ipra_subst dualWord [quo,subst_ap2]

theorem dual_word (p r k s d : PTm n) :
    Γ ⊢[PRAAx] dualWord p (query p r k s d) ≐ source p r k s d := by
  unfold dualWord source query chainInput data
  ipra_pair_simp using [subst_inst2]

theorem dual_entry (p r k s d l v i j : PTm n) :
    Γ ⊢[PRAAx] inst3 dualTable i j (key p r k s d l v) ≐
      cell p (dimension r k) (source p r k s d) l i j := by
  unfold key SpreadKrylov.args
  ipra_eval [dualTable,subst_cell,subst_dualWord]
  ipra_rw [dual_word] using [subst_cell]

theorem dual_view (p r k s d l v : PTm n) :
    Γ ⊢[PRAAx] view dualTable false false p r k l (key p r k s d l v) (source p r k s d) := by
  unfold view readRow
  ipra_enter [_hi,_hj] using [subst_key,subst_dimension,subst_inst3,subst_cell,subst_source,subst_address]
  exact dual_entry _ _ _ _ _ _ _ _ _

theorem chain_view (p r k s d l v a : PTm n) :
    let z := key p r k s d l v
    let N := dimension r k
    Γ ⊢[PRAAx] view (chainTable (reader owner)) true true p r k l (pairT a z)
      (transform p N s (basis p N s z a) (source p r k s d)) := by
  have src : Γ ⊢[PRAAx] inst2 (reader owner) zero (pairT a (key p r k s d l v)) ≐
      chainData p r k s d (inst2 owner a (key p r k s d l v)) l := read_key _ _ _ _ _ _ _ _ _
  dsimp only [view,readRow]
  ipra_enter [_hi,_hj] with [src] using [subst_key,subst_dimension,subst_inst3,subst_cell,subst_source,
    subst_chainData,subst_transform,subst_basis,subst_address]
  exact table_entry _ _ _ _ _ _ _ _ _ _ _ src

#print axioms dual_entry
#print axioms dual_view
#print axioms chain_view

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
