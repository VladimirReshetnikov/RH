import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.DifferenceCoordinates

/-! # Descending the remaining line constraints

If the expanded grid has zero sums in an earlier direction,
the successive differences of the corresponding line sums in
the input vanish. The initial padded value is zero. This recovers
the earlier constraint on each row, including the last free entry. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTrace

open_ipra
open SpreadRamifiedArray (transform subst_transform)
open SpreadRamifiedTensor (edge slot update subst_edge subst_slot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boundary (z N p b x i : PTm n) :=
  edge z i (trace (succ z) (N*z) p (slot z b i) x)
ipra_subst boundary

theorem boundary_step (z R N p b x i : PTm n)
    (hK : Γ ⊢[PRAAx] le one (R*succ z*N))
    (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N) (hi : Γ ⊢[PRAAx] lt i (succ z))
    (h : Γ ⊢[PRAAx] vanishes (succ z) N (succ z*R) (transform (R*succ z*N) z x)) :
    Γ ⊢[PRAAx] ZT.eq (boundary z N p b x (succ i)) (boundary z N p b x i) := by
  have line := read _ _ _ _ _ _ h (Order.mul_add_lt_mul hi hp) hb
  have step := ZT.toZ_eq (line_update z R N p b i x hK hp hb hi)
  rw [ZT.toZ_eq line,update,ZT.toZ_sub,ZT.toZ_natLit,Nat.cast_zero] at step
  exact ZT.derive (sub_eq_zero.mp step.symm)

theorem boundary_zero (z R N p b x t : PTm n)
    (hK : Γ ⊢[PRAAx] le one (R*succ z*N))
    (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N) (ht : Γ ⊢[PRAAx] le t (succ z))
    (h : Γ ⊢[PRAAx] vanishes (succ z) N (succ z*R) (transform (R*succ z*N) z x)) :
    Γ ⊢[PRAAx] ZT.eq (boundary z N p b x t) (ZT.natLit 0) := by
  ipra_induct_upto t using [ZT.eq,subst_boundary,ZT.natLit]
  · apply ZT.derive
    rw [boundary,edge_zero_index]
    simp
  · ipra_step [ih,hi] with [hK,hp,hb,ht,h] using
      [ZT.eq,subst_boundary,ZT.natLit,subst_vanishes,subst_transform]
    have step := boundary_step _ _ _ _ _ _ _ hK hp hb (lt_of_lt_of_le hi ht) h
    exact ZT.derive ((ZT.toZ_eq step).trans (ZT.toZ_eq ih))

theorem descend_line (z R N p b x i : PTm n)
    (hK : Γ ⊢[PRAAx] le one (R*succ z*N))
    (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N) (hi : Γ ⊢[PRAAx] lt i z)
    (h : Γ ⊢[PRAAx] vanishes (succ z) N (succ z*R) (transform (R*succ z*N) z x)) :
    Γ ⊢[PRAAx] zeroLine (succ z) (N*z) p (b*z+i) x := by
  have prev := boundary_zero z R N p b x (succ i) hK hp hb (le_trans hi (le_of_lt (le_refl (succ z)))) h
  have atI := ZT.toZ_eq prev
  rw [boundary,active _ _ _ hi] at atI
  have e : Γ ⊢[PRAAx] slot z b (succ i) ≐ b*z+i := congrAdd (.eqRefl _) (pred_succ i)
  ipra_rw [← e] using [subst_zeroLine]
  exact ZT.derive atI

theorem descend (z R N x : PTm n)
    (hz : Γ ⊢[PRAAx] le one z) (hK : Γ ⊢[PRAAx] le one (R*succ z*N))
    (h : Γ ⊢[PRAAx] vanishes (succ z) N (succ z*R) (transform (R*succ z*N) z x)) :
    Γ ⊢[PRAAx] vanishes (succ z) (N*z) R x := by
  unfold vanishes zeroBlock
  ipra_enter [hp,hu] with [hz,hK,h] using [subst_zeroLine,subst_vanishes,subst_transform]
  ipra_scope [p,u] sh Δ shifting [z]
  have pos := Common.pos_of_one_le hz
  ipra_rcases div_mod_at (x := u) pos as ⟨e,hi⟩
  have hb := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hu)
  have addr : Δ ⊢[PRAAx] u ≐ quo u z'*z'+rem u z' := e.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  ipra_rw [addr] using [subst_zeroLine]
  exact descend_line _ _ _ _ _ _ _ hK hp hb hi h

theorem peel_preserves (z R N y : PTm n)
    (hz : Γ ⊢[PRAAx] le one z) (hK : Γ ⊢[PRAAx] le one (R*succ z*N))
    (outer : Γ ⊢[PRAAx] vanishes (succ z) (R*succ z*N) one y)
    (h : Γ ⊢[PRAAx] vanishes (succ z) N (succ z*R) y) :
    Γ ⊢[PRAAx] vanishes (succ z) (N*z) R (peel (R*succ z*N) z y) := by
  have eq := restore_rows _ _ _ hK hz outer
  have dim : Γ ⊢[PRAAx] succ z*(R*succ z*N) ≐ succ z*R*succ z*N := by ipra_ring
  ipra_rw [dim] at eq using [subst_same]
  apply descend _ _ _ _ hz hK
  unfold vanishes zeroBlock
  ipra_enter [hp,hb] with [eq,h] using [subst_same,subst_zeroLine,subst_vanishes,subst_peel,subst_transform]
  exact ZT.derive ((trace_congr _ _ _ _ _ _ _ hp hb eq).trans (ZT.toZ_eq (read _ _ _ _ _ _ h hp hb)))

#print axioms descend
#print axioms peel_preserves

end LeanProofs.IPRA.Analysis.SpreadRamifiedTrace
