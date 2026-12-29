import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedExactPartners

/-! # When two residue matrices have conjugate lifts

For bounded codes the two finite indices decide the existence of
an exact pair of locally integral lifts in the scaled frame. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 26900

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalSlicedFrame (plane subst_plane)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k e i A m b r B C D U X Y L K : PTm n}

def conjugateLifts (p a k B C D U m b r X Y : PTm n) :=
  Fm.ex (realizesPair (Syn.shift p) (Syn.shift a) (Syn.shift k) (Syn.shift B) (Syn.shift C)
    (Syn.shift D) (Syn.shift U) (Syn.shift m) (Syn.shift b) (Syn.shift r)
    (Syn.shift X) (Syn.shift Y) (fstT (var 0)) (sndT (var 0)))

ipra_subst conjugateLifts [Syn.shift_subst,Syn.subst_shift,subst_realizesPair,subst_fstT,subst_sndT]

theorem conjugateLifts.of_pair (w : Γ ⊢[PRAAx] realizesPair p a k B C D U m b r X Y L K) :
    Γ ⊢[PRAAx] conjugateLifts p a k B C D U m b r X Y := by
  unfold conjugateLifts
  ipra_witness (pairT L K) using [subst_realizesPair,subst_fstT,subst_sndT]
  ipra_rw [fst_pair,snd_pair] using [subst_realizesPair]
  exact w

theorem frameKeys_iff_conjugateLifts (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (hx : Γ ⊢[PRAAx] lt X (size (pw p k) m m)) (hy : Γ ⊢[PRAAx] lt Y (size (pw p k) m m)) :
    Γ ⊢[PRAAx] Fm.iff (sourceKey p a k B C D U m b r (rationalLift (pw p k) m m X) ≐
      targetKey p a k B C D U m b r (rationalLift (pw p k) m m Y))
      (conjugateLifts p a k B C D U m b r X Y) := by
  refine .andI ?_ ?_
  · ipra_enter [eq] with [hp,x,hx,hy]
    exact conjugateLifts.of_pair (frameKeys_realize hp x hx hy eq)
  · ipra_enter [w] with [hp,x,hx,hy]
    unfold conjugateLifts at w
    ipra_obtain t := w with [hp,x,hx,hy] using [Fermat.subst_prime,subst_plane,subst_size,subst_ap2,
      subst_realizesPair,subst_sourceKey,subst_targetKey,subst_rationalLift]
    exact realizesPair.keys hp x hx hy t

#print axioms conjugateLifts.of_pair
#print axioms frameKeys_iff_conjugateLifts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
