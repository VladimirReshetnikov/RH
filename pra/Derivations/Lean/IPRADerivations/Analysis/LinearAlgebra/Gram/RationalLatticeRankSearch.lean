import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFramePairedChart
import IPRADerivations.Foundations.FilteredPreimage

/-! # Local rank maps from faithful coordinates

The inverse of a rank map is required only on its image. Search
the bounded list of stabilizer keys to recover that inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sends sends_at subst_sends separates subst_separates preimage preimage_eq subst_preimage)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G J Z p a t h x u N i : PTm n} {K A : PTm 2}

theorem member_of_stabilizes (stab : Γ ⊢[PRAAx] stabilizes G J Z (readRect p a a i) p a t h) :
    Γ ⊢[PRAAx] neg (inst2 memberProgram i (frameContext G J Z p a t h) ≐ zero) := by
  ipra_rw [memberProgram_at]
  exact (stabilizerBit_iff _ _ _ _ _ _ _ _).andE₂.impE stab

def searchRanks (A : PTm 2) (G J Z p a t h u : PTm n) : RankMap n :=
  let d := fstT (var 1)
  ⟨inst2 A (var 0) (sndT (var 1)),
    preimage memberProgram A (fstT d) (sndT d) (sndT (var 1)) (var 0),
    pairT (pairT (pw (pw p a) a) (frameContext G J Z p a t h)) u⟩

private theorem forward_at (A : PTm 2) (x y u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (inst2 A (var 0) (sndT (var 1))) i (pairT (pairT x y) u) ≐ inst2 A i u := by
  ipra_eval [subst_inst2]
  exact congrInst2 A (.eqRefl _) (snd_pair _ _)

private theorem decode_at (A : PTm 2) (x y u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (preimage memberProgram A (fstT (fstT (var 1))) (sndT (fstT (var 1)))
      (sndT (var 1)) (var 0)) i (pairT (pairT x y) u) ≐ preimage memberProgram A x y u i := by
  ipra_eval [subst_preimage]

theorem searchRanks_spec
    (ran : Γ ⊢[PRAAx] sends memberProgram K A (pw (pw p a) a) N (frameContext G J Z p a t h) x u)
    (sep : Γ ⊢[PRAAx] separates memberProgram A A (pw (pw p a) a) (frameContext G J Z p a t h) u u) :
    let F := searchRanks A G J Z p a t h u
    Γ ⊢[PRAAx] localRanks K F.forward F.decode G J Z p a t h N x F.arg := by
  dsimp only [searchRanks,localRanks]
  ipra_enter [hi,stab] with [ran,sep] using [subst_sends,subst_separates,subst_frameContext,
    subst_stabilizes,subst_readRect]
  have m := member_of_stabilizes stab
  have y := sends_at ran hi m
  ipra_rw* [forward_at,decode_at] using [subst_inst2]
  exact .andI y.andE₁ (.andI y.andE₂ (preimage_eq sep hi m))

#print axioms searchRanks_spec

end LeanProofs.IPRA.Analysis.RationalLatticeBox
