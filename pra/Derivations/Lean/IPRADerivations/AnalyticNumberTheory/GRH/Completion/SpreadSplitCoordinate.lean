import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitTurnSeparation

/-! Coordinates in a retained basis act on vectors in the
original order. Only the row of the inverse matrix moves
to its corresponding block address. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def inverseAt (p N s z a : PTm n) := reciprocal p N s (basis p N s z a)

def coordinate (p r k s l z a i j : PTm n) :=
  cell p (dimension r k) (inverseAt p (dimension r k) s z a) l (toBlock r k i) j

def readCoord (a i j z t info : PTm n) :=
  let h := LocalImages.header (sndT t)
  coordinate (fstT (fstT h)) (fstT (fstT info)) (sndT (fstT info)) (sndT h) (fstT t) z a i j

def coordTable : PTm 3 :=
  let x := var 2
  let z := sndT x
  readCoord (fstT x) (var 0) (var 1) z (sndT (sndT (sndT z))) (inst2 (reader owner) zero x)

ipra_subst inverseAt
ipra_subst coordinate
ipra_subst readCoord [LocalImages.subst_header]

theorem read_coord (p r k s d l a i j z g : PTm n) :
    Γ ⊢[PRAAx] readCoord a i j z (pairT l (query p r k s d)) (chainData p r k s d g l) ≐
      coordinate p r k s l z a i j := by
  have h : Γ ⊢[PRAAx] LocalImages.header (query p r k s d) ≐ parameters p (dimension r k) s :=
    LocalImages.source_header p (dimension r k) s (support p r k s) d
      (blockPayload p r k s (chainForm p r k s))
  dsimp only [readCoord]
  ipra_rw [snd_pair l (query p r k s d),h] using [subst_coordinate,LocalImages.subst_header]
  unfold chainData parameters
  ipra_pair_simp using [subst_coordinate,subst_chainMatrix,subst_query]

theorem coord_entry (p r k s d l v a i j : PTm n) :
    let z := key p r k s d l v
    Γ ⊢[PRAAx] inst3 coordTable i j (pairT a z) ≐ coordinate p r k s l z a i j := by
  intro z
  have src : Γ ⊢[PRAAx] inst2 (reader owner) zero (pairT a z) ≐
      chainData p r k s d (inst2 owner a z) l := read_key _ _ _ _ _ _ _ _ _
  simp only [inst3,coordTable,subst_readCoord,subst_fstT,subst_sndT,subst_inst2,
    PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  change Γ ⊢[PRAAx] readCoord (fstT (pairT a z)) i j (sndT (pairT a z))
    (sndT (sndT (sndT (sndT (pairT a z))))) (inst2 (reader owner) zero (pairT a z)) ≐ _
  ipra_rw [src,fst_pair a z,snd_pair a z] using [subst_readCoord,subst_coordinate]
  unfold z key SpreadKrylov.args
  refine Prf.eqTrans ?_ (read_coord p r k s d l a i j _ (inst2 owner a z))
  ipra_pair_simp using [subst_readCoord,subst_chainData,subst_inst2]

theorem coord_row (p r k s d l v a j : PTm n) :
    let z := key p r k s d l v
    Γ ⊢[PRAAx] inst2 (SpreadKrylov.rows coordTable) j (pairT a z) ≐
      coordinate p r k s l z a (r+r) j :=
  (SpreadKrylov.rows_at _ _ _ _ _ _ _).eqTrans (coord_entry _ _ _ _ _ _ _ _ _ _)

#print axioms coord_entry
#print axioms coord_row

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
