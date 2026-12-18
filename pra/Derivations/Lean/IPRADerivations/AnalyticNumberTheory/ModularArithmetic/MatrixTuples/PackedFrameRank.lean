import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameBounds
import IPRADerivations.Core.OrderTactics

/-! # Finding the first length without an invariant frame

At length zero there is the empty frame. At length t+1 any frame with
positive block size would have more columns than rows. Bounded search
thus finds a frame with no extension. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Search (mu search_found search_minimal)
open LeanProofs.IPRA.OrderTactics (one_le_of_ne_zero)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t d : PTm n}

private def counts : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  frameCount (fstT a) (fstT (sndT a)) (sndT (sndT a)) (var 0) (fstT b) (sndT b)

def frameRank (p t d T B : PTm n) := pred (mu counts (succ (succ t)) (homData p t d T B))

def maximalFrame (p t d T B : PTm n) := chosenFrame p t d (frameRank p t d T B) T B

ipra_subst frameRank [mu,subst_homData,subst_ap2]
ipra_subst maximalFrame [subst_chosenFrame,subst_frameRank]

private theorem counts_at (p t d k T B : PTm n) :
    Γ ⊢[PRAAx] inst2 counts k (homData p t d T B) ≐ frameCount p t d k T B := by
  unfold homData shape
  ipra_eval [counts,subst_frameCount]

theorem frameRank_spec (t T B : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) :
    let k := frameRank p t d T B
    Γ ⊢[PRAAx] le one (frameCount p t d k T B) ⋏ frameCount p t d (succ k) T B ≐ zero := by
  have hl : Γ ⊢[PRAAx] lt t (d * succ t) := by ipra_le! with [hd]
  have h := (counts_at _ _ _ _ _ _).eqTrans (frameCount_too_wide T B hp hl)
  have a := (search_found h (le_refl _)).andE₂.andE₁
  let k := mu counts (succ (succ t)) (homData p t d T B)
  ipra_cases (zero_or_succ k) as [empty,pos] with [a,hp]
  · have z := (counts_at p t d zero T B).eqTrans (frameCount_zero _ _ _ _ (le_trans Common.one_le_two hp))
    exact .botE _ (one_ne_zero _ (z.eqSymm.eqTrans ((congrInst2 counts empty.eqSymm (.eqRefl _)).eqTrans a)))
  have lt := le_congr pos (.eqRefl _) (le_refl k)
  exact .andI (le_congr (.eqRefl _) (counts_at _ _ _ _ _ _) (one_le_of_ne_zero (search_minimal lt)))
    ((counts_at _ _ _ _ _ _).eqSymm.eqTrans ((congrInst2 counts pos.eqSymm (.eqRefl _)).eqTrans a))

theorem frameRank_bound (t T B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (d * frameRank p t d T B) t :=
  frame_width hp (frameRank_spec t T B hp hd).andE₁

theorem maximalFrame_spec (t T B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) :
    let k := frameRank p t d T B
    let M := maximalFrame p t d T B
    Γ ⊢[PRAAx] lt M (size p t (d*k)) ⋏ neg (inst2 frameBody M (frameData p t d k T B) ≐ zero) :=
  chosenFrame_spec (frameRank_spec t T B hp hd).andE₁

#print axioms frameRank_bound
#print axioms maximalFrame_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
