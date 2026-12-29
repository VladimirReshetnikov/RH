import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitAddress

/-! # Disjointness of the selected pieces of a finite family

A matrix matches a position when its signature selects the row,
the row and piece indices are active, and it lies in that shear
piece. The signature determines the representative and the frame
test determines both diagonal words. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 20900

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis.RationalMatrixValuation (traceSignature subst_traceSignature)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x i j K u v : PTm n}

def splitMatch (F G B : PTm 2) (p a m L x K i u : PTm n) :=
  let b := splitData G B p a m L x i
  splitMark G p a m L x i u ≐ one ⋏
    splitKey G p a m x i ≐ traceSignature p (pieceDepth a) m (m+a) K ⋏
    shearPiece F p a m (fstT b) (fstT (sndT b)) (fstT u) (fstT (sndT u)) (sndT (sndT u)) K

def splitAt (F G B : PTm 2) (p a m L x K v : PTm n) :=
  let limit := pieceLimit p a m
  splitMatch F G B p a m L x K (quo v limit) (rem v limit)

ipra_subst splitMatch [subst_splitMark,subst_splitKey,subst_traceSignature,subst_pieceDepth,
  subst_shearPiece,subst_splitData,subst_fstT,subst_sndT]
ipra_subst splitAt [subst_splitMatch,subst_pieceLimit,subst_ap2]

theorem splitMatch.unique (h : Γ ⊢[PRAAx] splitMatch F G B p a m L x K i u)
    (g : Γ ⊢[PRAAx] splitMatch F G B p a m L x K j v) :
    Γ ⊢[PRAAx] i ≐ j ⋏ u ≐ v := by
  ipra_obtain ⟨mark,key,hu⟩ := h
  ipra_obtain ⟨mark',key',hv⟩ := g
  ipra_obtain ⟨fix,cu⟩ := splitMark_read mark
  ipra_obtain ⟨fix',cv⟩ := splitMark_read mark'
  have e := splitOwner_unique G p a m L x fix fix' (key.eqTrans key'.eqSymm)
  ipra_rw [← e] at hv using [subst_shearPiece,subst_splitData,subst_fstT,subst_sndT]
  ipra_obtain ⟨z,w,t⟩ := shearPiece.unique hu hv
  exact .andI e (cu.eqSymm.eqTrans ((Common.congrPairT z (Common.congrPairT w t)).eqTrans cv))

theorem splitAt.unique (h : Γ ⊢[PRAAx] splitAt F G B p a m L x K u)
    (g : Γ ⊢[PRAAx] splitAt F G B p a m L x K v) :
    Γ ⊢[PRAAx] u ≐ v := by
  ipra_obtain ⟨q,r⟩ := splitMatch.unique h g
  let b := pieceLimit p a m
  exact ipra_chain [div_mod_eq u b,congrAdd (congrMul (.eqRefl b) q) r,← div_mod_eq v b]

#print axioms splitMatch.unique
#print axioms splitAt.unique

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
