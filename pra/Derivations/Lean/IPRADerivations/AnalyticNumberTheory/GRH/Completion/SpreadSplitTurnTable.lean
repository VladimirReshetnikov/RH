import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLocalTurn

/-! Read the actual relative matrix in chain order. Use the
same group words, key and place as the projected image list.
The two coordinates must both be converted to block order. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def blockCell (p r k l m i j : PTm n) :=
  cell p (dimension r k) m l (toBlock r k i) (toBlock r k j)

def turnCell (V : PTm 2) (U : PTm 3) (a i j z t info : PTm n) :=
  let h := LocalImages.header (sndT t)
  let p := fstT (fstT h)
  let r := fstT (fstT info)
  let k := sndT (fstT info)
  blockCell p r k (fstT t) (turn V U p (dimension r k) (sndT h) z a) i j

def turnTable (V : PTm 2) (U : PTm 3) : PTm 3 :=
  let x := var 2
  let z := sndT x
  turnCell V U (fstT x) (var 0) (var 1) z (sndT (sndT (sndT z))) (inst2 (reader owner) zero x)

ipra_subst blockCell
ipra_subst turnCell [LocalImages.subst_header]

theorem table_lookup (V : PTm 2) (U : PTm 3) (p N L v t a i j : PTm n) :
    let z := SpreadKrylov.args p N L (pairT v t)
    Γ ⊢[PRAAx] inst3 (turnTable V U) i j (pairT a z) ≐
      turnCell V U a i j z t (inst2 (reader owner) zero (pairT a z)) := by
  intro z
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT a z] (turnTable V U) ≐ _
  simp only [turnTable,subst_turnCell,subst_fstT,subst_sndT,subst_inst2,
    PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  change Γ ⊢[PRAAx] turnCell V U (fstT (pairT a z)) i j (sndT (pairT a z))
    (sndT (sndT (sndT (sndT (pairT a z))))) (inst2 (reader owner) zero (pairT a z)) ≐ _
  unfold z SpreadKrylov.args
  ipra_pair_simp using [subst_turnCell,subst_inst2]

theorem turn_cell (V : PTm 2) (U : PTm 3) (p r k s d l a i j z g : PTm n) :
    Γ ⊢[PRAAx] turnCell V U a i j z (pairT l (query p r k s d)) (chainData p r k s d g l) ≐
      blockCell p r k l (turn V U p (dimension r k) s z a) i j := by
  have h : Γ ⊢[PRAAx] LocalImages.header (query p r k s d) ≐ parameters p (dimension r k) s :=
    LocalImages.source_header p (dimension r k) s (support p r k s) d
      (blockPayload p r k s (chainForm p r k s))
  dsimp only [turnCell]
  ipra_rw [snd_pair l (query p r k s d),h] using [subst_blockCell,subst_turn,subst_dimension,
    LocalImages.subst_header]
  unfold chainData parameters
  ipra_pair_simp using [subst_blockCell,subst_turn,subst_dimension,subst_chainMatrix,subst_query]

theorem turn_entry (V : PTm 2) (U : PTm 3) (p r k s d l v a i j : PTm n) :
    let z := key p r k s d l v
    Γ ⊢[PRAAx] inst3 (turnTable V U) i j (pairT a z) ≐
      blockCell p r k l (turn V U p (dimension r k) s z a) i j := by
  intro z
  refine (table_lookup V U p (dimension r k) (r+r) v (pairT l (query p r k s d)) a i j).eqTrans ?_
  have src : Γ ⊢[PRAAx] inst2 (reader owner) zero (pairT a z) ≐
      chainData p r k s d (inst2 owner a z) l := read_key _ _ _ _ _ _ _ _ _
  ipra_rw [src] using [subst_turnCell,subst_blockCell,subst_turn]
  exact turn_cell _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms table_lookup
#print axioms turn_entry

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
