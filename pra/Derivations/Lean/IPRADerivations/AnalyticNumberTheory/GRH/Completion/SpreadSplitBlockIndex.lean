import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDetection

/-! Number the strict upper blocks of sizes 1,…,1,k+1,1,…,1.
Pair row a of the first r rows with the part of column r+k+1+a
below those rows. Their lengths add to N+k independently of a.
Use the full length as the marker for a forbidden entry. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def width (r k : PTm n) := dimension r k+k

def rightStart (r k : PTm n) := succ (r+k)

def blockIndex (r k i j : PTm n) :=
  let stop := upper r k
  let R := rightStart r k
  let W := width r k
  cut i j (cut i r (i*W+(j+k)) (cut j R stop (monus j R*W+monus i r))) stop

def inBlock (r k a b : PTm n) :=
  cut b (succ (k+a)) (pairT (r+b) (rightStart r k+a)) (pairT a (monus b k))

def blockEntry (r k t : PTm n) :=
  inBlock r k (quo t (width r k)) (rem t (width r k))

ipra_subst width
ipra_subst rightStart
ipra_subst blockIndex
ipra_subst inBlock
ipra_subst blockEntry

theorem block_size (r k : PTm n) :
    Γ ⊢[PRAAx] upper r k ≐ r*width r k := by
  unfold upper width dimension
  ipra_ring

theorem block_width (r k : PTm n) : Γ ⊢[PRAAx] le one (width r k) := by
  ipra_le! using [width,dimension]

theorem index_below (r k i j : PTm n) (e : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] blockIndex r k i j ≐ upper r k :=
  cut_after _ _ e

theorem index_first (r k i j : PTm n) (e : Γ ⊢[PRAAx] lt i j) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] blockIndex r k i j ≐ i*width r k+(j+k) :=
  (cut_before _ _ e).eqTrans (cut_before _ _ hi)

theorem index_middle (r k i j : PTm n) (e : Γ ⊢[PRAAx] lt i j) (hi : Γ ⊢[PRAAx] le r i)
    (hj : Γ ⊢[PRAAx] lt j (rightStart r k)) :
    Γ ⊢[PRAAx] blockIndex r k i j ≐ upper r k :=
  (cut_before _ _ e).eqTrans ((cut_after _ _ hi).eqTrans (cut_before _ _ hj))

theorem index_last (r k i j : PTm n) (e : Γ ⊢[PRAAx] lt i j) (hi : Γ ⊢[PRAAx] le r i)
    (hj : Γ ⊢[PRAAx] le (rightStart r k) j) :
    Γ ⊢[PRAAx] blockIndex r k i j ≐ monus j (rightStart r k)*width r k+monus i r :=
  (cut_before _ _ e).eqTrans ((cut_after _ _ hi).eqTrans (cut_after _ _ hj))

theorem block_entry (r k a b : PTm n) (hb : Γ ⊢[PRAAx] lt b (width r k)) :
    Γ ⊢[PRAAx] blockEntry r k (a*width r k+b) ≐ inBlock r k a b := by
  have e := BlockSum.qr_block (i := a) (Common.pos_of_one_le (block_width r k)) hb
  unfold blockEntry
  ipra_rw [e.andE₁,e.andE₂] using [subst_inBlock]

#print axioms block_size
#print axioms index_first
#print axioms index_last
#print axioms block_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
