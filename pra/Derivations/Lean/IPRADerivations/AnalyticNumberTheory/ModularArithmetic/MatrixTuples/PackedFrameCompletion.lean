import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameGrowth

/-! # Full invariant frames and their inverse maps

The chosen inverse of a square frame intertwines the actions in the
opposite direction. It takes the original frame to the first columns
of the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d k s T B X : PTm n}

/-- Complete a k-block frame in a space of s blocks. -/
def completion (p d k s T B X : PTm n) :=
  grow p (d*s) d k T B X (monus s k)

def completes (p d k s T B X L : PTm n) :=
  let t := d*s
  let E := headIn p (d*k) (d*monus s k)
  let R := frameInverse p t t L
  let C := copies p d s B
  basisChange p t L R ⋏
    (mul p t t t T L ≐ mul p t t t L C) ⋏
    (mul p t t t C R ≐ mul p t t t R T) ⋏
    (mul p t t (d*k) L E ≐ X) ⋏ mul p t t (d*k) R X ≐ E

ipra_subst completion [subst_grow]
ipra_subst completes [subst_basisChange,subst_frameInverse,subst_copies,subst_mul,subst_headIn]

theorem completion_spec (hp : Γ ⊢[PRAAx] le two p)
    (hT : Γ ⊢[PRAAx] lt T (size p (d*s) (d*s)))
    (hx : Γ ⊢[PRAAx] lt X (size p (d*s) (d*k))) (hk : Γ ⊢[PRAAx] le k s)
    (m : Γ ⊢[PRAAx] member p (d*s) d s T B (completion p d k s T B X)) :
    Γ ⊢[PRAAx] completes p d k s T B X (completion p d k s T B X) := by
  let L := completion p d k s T B X
  let R := frameInverse p (d*s) (d*s) L
  have parts := of_frameBody m.andE₂
  have basis : Γ ⊢[PRAAx] basisChange p (d*s) L R :=
    .andI m.andE₁ (frameInverse_spec parts.andE₂)
  have inv := factor_intertwines hp basis.andE₂.andE₂ parts.andE₁
    ((mul_unit hp hT).eqTrans (unit_mul hp hT).eqSymm) (basisChange_reverse hp basis)
  have split := (congrMul (.eqRefl d) (eq_add_of_le hk)).eqTrans (IPRA.mul_add _ _ _)
  have first := grow_first T B (monus s k) hp split hx
  have small := headIn_lt (le_trans Common.one_le_two hp) split
  exact .andI basis (.andI parts.andE₁ (.andI inv (.andI first
    ((mul_eq _ _ _ _ (.eqRefl _) first.eqSymm).eqTrans (frame_recovers hp basis.andE₂.andE₂ small)))))

#print axioms completion_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages
