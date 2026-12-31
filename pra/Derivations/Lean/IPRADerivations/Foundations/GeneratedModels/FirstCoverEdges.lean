import IPRADerivations.Core.MultiSums
import IPRADerivations.Foundations.GeneratedModels.FirstCoverDigits
import IPRADerivations.Foundations.GuardedTotalization

/-! # Reading two representatives from a packed edge

The source uses the current digit. The target uses the next digit
inside the tuple and a separately supplied row at its boundary.
This avoids interpreting a padding digit as a class index. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftTuple (edge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def edgeSource (R : PTm 3) (tag : PTm 2) (b y : PTm 1) (z a : PTm n) :=
  inst2 (representative R tag b y) (pairT (fstT a) (fstT (sndT a))) z

def edgeTarget (R : PTm 3) (tag : PTm 2) (b y : PTm 1) (z m e a : PTm n) :=
  let k := succ (fstT a)
  sel (eqb k m) e (inst2 (representative R tag b y) (pairT k (sndT (sndT a))) z)

ipra_subst edgeSource [subst_inst2,subst_pairT,subst_fstT,subst_sndT]
ipra_subst edgeTarget [sel,subst_eqb,subst_inst2,subst_pairT,subst_fstT,subst_sndT]

variable {R : PTm 3} {tag : PTm 2} {b y : PTm 1} {z p j a m : PTm n}

theorem edge_source (ha : Γ ⊢[PRAAx] a ≐ edge (radix R tag b y) z p j) :
    Γ ⊢[PRAAx] edgeSource R tag b y z a ≐ digitRow R tag b y z p j := by
  ipra_rw [ha] using [subst_edgeSource]
  unfold edgeSource edge digitRow
  ipra_rw [fst_pair,snd_pair,fst_pair] using [subst_inst2,subst_pairT,subst_fstT]

theorem edge_target (m e : PTm n) (ha : Γ ⊢[PRAAx] a ≐ edge (radix R tag b y) z p j) :
    Γ ⊢[PRAAx] edgeTarget R tag b y z m e a ≐
      sel (eqb (succ j) m) e (digitRow R tag b y z p (succ j)) := by
  ipra_rw [ha] using [subst_edgeTarget]
  dsimp only [edgeTarget,edge,digitRow,sel]
  ipra_rw [fst_pair,snd_pair,snd_pair] using [subst_eqb,subst_inst2,subst_pairT,subst_sndT]

theorem edge_target_inside (e : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ edge (radix R tag b y) z p j) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] edgeTarget R tag b y z m e a ≐ digitRow R tag b y z p (succ j) :=
  (edge_target m e ha).eqTrans (sel_zero (eqb_zero_of_lt hj))

theorem edge_target_last (e : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ edge (radix R tag b y) z p j) (hj : Γ ⊢[PRAAx] succ j ≐ m) :
    Γ ⊢[PRAAx] edgeTarget R tag b y z m e a ≐ e :=
  (edge_target m e ha).eqTrans (sel_one (eqb_of_eq hj))

#print axioms subst_edgeSource
#print axioms subst_edgeTarget
#print axioms edge_source
#print axioms edge_target
#print axioms edge_target_inside
#print axioms edge_target_last

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
