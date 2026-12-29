import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitTable
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceIndex

/-! # One active address per representative and shear piece

A rectangular list ranges over the family and a uniform bound
on piece indices. A position contributes only when the row is
its own representative and the piece number encodes its decoded
triple. This second test removes unused pairing codes. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 18800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G F : PTm 2} {p a m L x i u z W T K d y : PTm n}

def pieceRecode (u : PTm n) := pieceIndex (fstT u) (fstT (sndT u)) (sndT (sndT u))

def splitMark (G : PTm 2) (p a m L x i u : PTm n) :=
  eqb (pairT (splitOwner G p a m L x i) (pieceRecode u)) (pairT i u)

def splitAddress (p a m i z W T : PTm n) :=
  i * pieceLimit p a m + pieceIndex z W T

ipra_subst pieceRecode [subst_pieceIndex,subst_fstT,subst_sndT]
ipra_subst splitMark [subst_eqb,subst_pairT,subst_splitOwner,subst_pieceRecode]
ipra_subst splitAddress [subst_pieceLimit,subst_pieceIndex]

theorem pieceRecode_index (z W T : PTm n) :
    Γ ⊢[PRAAx] pieceRecode (pieceIndex z W T) ≐ pieceIndex z W T := by
  unfold pieceRecode pieceIndex
  ipra_rw* [fst_pair,snd_pair] using [subst_pairT,subst_fstT,subst_sndT]

theorem splitMark_on (z W T : PTm n) (h : Γ ⊢[PRAAx] splitOwner G p a m L x i ≐ i) :
    Γ ⊢[PRAAx] splitMark G p a m L x i (pieceIndex z W T) ≐ one :=
  eqb_of_eq (Common.congrPairT h (pieceRecode_index z W T))

theorem splitMark_read (h : Γ ⊢[PRAAx] splitMark G p a m L x i u ≐ one) :
    Γ ⊢[PRAAx] splitOwner G p a m L x i ≐ i ⋏ pieceRecode u ≐ u :=
  pair_components (Common.eq_of_eqb h)

theorem splitAddress_read (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i L)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K) :
    let v := splitAddress p a m i z W T
    let b := pieceLimit p a m
    Γ ⊢[PRAAx] lt v (L*b) ⋏ quo v b ≐ i ⋏ rem v b ≐ pieceIndex z W T := by
  have low := shearPiece.index_lt hp h
  exact .andI (Order.mul_add_lt_mul hi low)
    (div_mod_unique_at (.eqRefl _) (congrAdd (mul_comm _ _) (.eqRefl _)) low)

theorem splitRow_lt (h : Γ ⊢[PRAAx] lt u (L * pieceLimit p a m)) :
    Γ ⊢[PRAAx] lt (quo u (pieceLimit p a m)) L :=
  Division.quo_lt_of_lt_mul (.eqRefl _) (lt_congr (.eqRefl _) (mul_comm _ _) h)

#print axioms pieceRecode_index
#print axioms splitMark_on
#print axioms splitMark_read
#print axioms splitAddress_read
#print axioms splitRow_lt

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
