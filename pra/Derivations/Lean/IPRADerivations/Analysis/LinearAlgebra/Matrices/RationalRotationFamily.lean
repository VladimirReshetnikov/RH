import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationTable
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTaggedCycles

/-! # Commuting cyclic actions on a union of residue boxes

At every point of each box put a copy of the same vector space.
The matrices below move between copies by the identity. Their period,
commutation and orbit trace estimates need no matrix inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open RationalCyclicAction (commuting centralizes commutes subst_commutes subst_commuting
  periodic subst_periodic traceBound subst_traceBound nonpositiveFamily subst_nonpositivePowers
  trace_bound_of_nonpositive subst_power)
open RationalMatrixAlgebra (subst_matEq subst_identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d f i k s : PTm n}

private def rotationBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let d := fstT x
  let f := sndT x
  let B := fstT y
  permute (move d f B (var 0)) (sndT y) (pw d f * B)

def rotations (d f B m : PTm n) :=
  sequence rotationBody f (pairT (pairT d f) (pairT B m))

ipra_subst rotations

theorem rotation_at (d B m : PTm n) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] entry (rotations d f B m) i ≐ permute (move d f B i) m (pw d f * B) := by
  refine (sequence_decode rotationBody hi).eqTrans ?_
  ipra_eval [rotationBody,subst_permute,subst_move]

theorem rotation_pair (B m : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i f) (hk : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] commutes (entry (rotations d f B m) i) (entry (rotations d f B m) k)
      (pw d f * B * m) := by
  ipra_rw [rotation_at d B m hi,rotation_at d B m (lt_of_lt_of_le hk (le_of_lt hi))]
    using [subst_commutes]
  have a := move_range f B i hd
  have b := move_range f B k hd
  exact tagged_commutes (permute_tagged m a) (permute_tagged m b)
    (permute_square m a b (moves_commute B hd hi hk))

theorem rotations_commute (f B m : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] commuting (rotations d f B m) (pw d f * B * m) f := by
  unfold commuting centralizes
  ipra_enter [hi,hk] with [hd] using [subst_commutes,subst_rotations,subst_entry]
  exact rotation_pair _ _ hd hi hk

theorem rotations_periodic (f B m : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] periodic (rotations d f B m) (pw d f * B * m) d f := by
  unfold periodic
  ipra_enter [hi] with [hd] using [subst_matEq,subst_power,subst_identityMat,subst_entry,subst_rotations]
  ipra_scope i sh Δ shifting [d,f,B,m]
  ipra_rw [rotation_at d' B' m' hi] using [subst_matEq,subst_power]
  have a := move_range f' B' i hd
  exact tagged_power_identity (permute_tagged m' a) (permute_returns m' a (move_closes B' hd hi))

theorem rotations_trace (z f B m : PTm n) :
    let s := pw (succ z) f * B * m
    Γ ⊢[PRAAx] traceBound (rotations (succ z) f B m) s (succ z) f s := by
  apply trace_bound_of_nonpositive
  unfold nonpositiveFamily
  ipra_enter [hi] using [subst_nonpositivePowers,subst_entry,subst_rotations]
  ipra_scope i sh Δ shifting [z,f,B,m]
  have hd := Common.one_le_succ (Γ := Δ) z'
  ipra_rw [rotation_at (succ z') B' m' hi] using [subst_nonpositivePowers]
  exact nonpositive_of_labels (permute_tagged m' (move_range f' B' i hd)) (move_labels B' hd hi)

theorem rotation_laws (z f B m : PTm n) (dim : Γ ⊢[PRAAx] s ≐ pw (succ z) f * B * m) :
    let T := rotations (succ z) f B m
    Γ ⊢[PRAAx] commuting T s f ⋏ periodic T s (succ z) f ⋏ traceBound T s (succ z) f s := by
  dsimp only
  ipra_rw [dim] using [subst_commuting,subst_periodic,subst_traceBound]
  have hd := Common.one_le_succ (Γ := Γ) z
  exact .andI (rotations_commute f B m hd)
    (.andI (rotations_periodic f B m hd) (rotations_trace z f B m))

#print axioms rotation_at
#print axioms rotation_laws

end LeanProofs.IPRA.Analysis.RationalBlockProjection
