import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAutomorphism

/-! A representative consists of a marked isometry to a split
target, its reverse congruences, and its complement class.
Dividing the recorded label by the local degree recovers the class.
The remainder suffices to match the entire integral image. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepresentative

open_ipra
open SpreadMassNeighbors (degree subst_degree)
open SpreadNeighborAtlas
open SpreadNeighborCongruence (Split code subst_code)
open SpreadNeighborIsometries (Matrices chart subst_chart)
open SpreadNeighborUniqueness (listed subst_listed)
open SpreadNeighborLattice (realizes subst_realizes inverse)
open SpreadNeighborGroup (complete)
open SpreadNeighborAutomorphism (install member)
open SpreadNeighborMatched (link)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Family where
  localData : Split
  matrices : Matrices
  atlas : Atlas
  size : PTm 1
  forms : PTm 2
  complement : PTm 2

def indexed (B : Family) := install B.matrices B.atlas B.size

def tag (B : Family) (p i f d x : PTm n) :=
  degree p i f * inst2 B.complement d x + code B.localData p i f (pairT d x)

def row (B : Family) (p i f J M N d x : PTm n) :=
  let U := B.matrices
  let A := B.atlas
  lt (inst2 B.complement d x) J ⋏ (label A d x ≐ tag B p i f d x) ⋏
    (width A d x ≐ inst2 A.source (label A d x) x) ⋏
    chart U A N d x ⋏ listed U A N d x ⋏
    realizes B.localData B.forms p i f M N (pairT d x) (pairT (inst2 B.complement d x) x)
      (pairT (owner d) x) (inst2 U.map d x) (inst2 U.inverse d x)

ipra_subst tag [subst_degree,subst_code]
ipra_subst row [subst_label,subst_tag,subst_width,subst_chart,subst_listed,subst_realizes,subst_owner]

variable {B : Family} {p i f J M N d e x : PTm n}

theorem below (B : Family) (p i f d x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] lt (code B.localData p i f (pairT d x)) (degree p i f) :=
  SpreadNeighborRecord.below _ _ _ _ _ _ hp

theorem fits (hp : Γ ⊢[PRAAx] Primes.prime p) (h : Γ ⊢[PRAAx] row B p i f J M N d x) :
    Γ ⊢[PRAAx] lt (label B.atlas d x) (J*degree p i f) := by
  refine lt_congr h.andE₂.andE₁.eqSymm (.eqRefl _) ?_
  unfold tag
  ipra_le 𝔞 (degree p i f)*sl h.andE₁ + sl (below B p i f d x hp)

theorem chart_inverse {A : Atlas} {U : Matrices} (h : Γ ⊢[PRAAx] chart U A N d x) :
    Γ ⊢[PRAAx] inverse (inst2 U.map d x) (inst2 U.inverse d x) N :=
  .andI h.andE₁ h.andE₂.andE₁

theorem match_charts (hp : Γ ⊢[PRAAx] Primes.prime p) (hN : Γ ⊢[PRAAx] inst1 B.size x ≐ N)
    (groups : Γ ⊢[PRAAx] complete B.matrices B.atlas B.forms M N x)
    (hd : Γ ⊢[PRAAx] live B.atlas d x) (he : Γ ⊢[PRAAx] live B.atlas e x)
    (a : Γ ⊢[PRAAx] row B p i f J M N d x) (b : Γ ⊢[PRAAx] row B p i f J M N e x)
    (j : Γ ⊢[PRAAx] label B.atlas e x ≐ label B.atlas d x) :
    Γ ⊢[PRAAx] link B.matrices (indexed B) N d e x := by
  ipra_obtain ⟨_,ad,_,cd,_,rd⟩ := a
  ipra_obtain ⟨_,be,_,ce,_,re⟩ := b
  have parts := euclid_unique (be.eqSymm.eqTrans (j.eqTrans ad))
    (below B p i f e x hp) (below B p i f d x hp)
  ipra_rw [parts.andE₁] at re using [subst_realizes]
  have t := SpreadNeighborLattice.transition hp parts.andE₂.eqSymm
    (chart_inverse cd) (chart_inverse ce) rd re
  exact member hN groups hd he t

#print axioms fits
#print axioms match_charts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepresentative
