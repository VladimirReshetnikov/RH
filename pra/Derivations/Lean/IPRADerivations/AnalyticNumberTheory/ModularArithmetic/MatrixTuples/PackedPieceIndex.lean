import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearPiece

/-! # A uniform range for the indices of shear pieces

The frame index and its two diagonal residues determine a single
natural number. Bounding both block widths by the ambient dimension
gives a search limit independent of the polynomial and the matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalSmithCut (cut_le)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m b c r k X Y K d y z W T : PTm n}

def pieceIndex (z W T : PTm n) := pairT z (pairT W T)

def pieceLimit (p a m : PTm n) :=
  let B := size (pw p (a+one)) m m
  succ (pairT (shearCandidateSize p a (a+one) m) (pairT B B))

ipra_subst pieceIndex [subst_pairT]
ipra_subst pieceLimit [subst_pairT,subst_shearCandidateSize,subst_size,subst_ap2]

theorem size_mono (hp : Γ ⊢[PRAAx] le one p) (hb : Γ ⊢[PRAAx] le b m)
    (hc : Γ ⊢[PRAAx] le c r) :
    Γ ⊢[PRAAx] le (size p b c) (size p m r) :=
  le_trans (pw_le_pw c (pw_le_pw_exp hp hb)) (pw_le_pw_exp (pw_one_le hp m) hc)

theorem packedBlock_lt (k Y X K m b c : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (packedBlock p k Y X K m b c) (size (pw p k) b c) :=
  localPack_lt k b c _ hp

private theorem block_le (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le b m)
    (e : Γ ⊢[PRAAx] packedBlock p k Y X K m b b ≐ W) :
    Γ ⊢[PRAAx] le W (size (pw p k) m m) :=
  le_trans (le_of_lt (lt_congr e (.eqRefl _) (packedBlock_lt k Y X K m b b hp)))
    (size_mono (pw_one_le (le_trans Common.one_le_two hp.andE₁) k) hb hb)

theorem shearPiece.index_lt (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K) :
    Γ ⊢[PRAAx] lt (pieceIndex z W T) (pieceLimit p a m) := by
  ipra_obtain ⟨hz,_,u⟩ := h
  dsimp only [inFrame,polynomialFibre,shearFibre] at u
  ipra_obtain ⟨_,_,_,w,t⟩ := u
  have hb : Γ ⊢[PRAAx] le (shearCandidateWidth p a (a+one) m z) m := cut_le _ _ _ _
  exact Order.lt_succ_of_le (pairT_mono (le_of_lt hz)
    (pairT_mono (block_le hp hb w) (block_le hp (Common.monus_le_self _ _) t)))

#print axioms size_mono
#print axioms packedBlock_lt
#print axioms shearPiece.index_lt

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
