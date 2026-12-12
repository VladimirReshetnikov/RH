import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisProducts

/-! The dual part of a reverse local membership test gives a
concrete source vector. Store the recovered coefficient on the
pivot axis. Its image under the transposed negative matrix is the
required second component, including the zero generator case. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNegativePreimage

open_ipra
open SpreadNeighborGenerator (position subst_position inside)
open SpreadNeighborBasisChange (Basis size negative)
open SpreadNeighborMatrix (transpose)
open SpreadNeighborTest (data test subst_data detects)
open SpreadNeighborReflexive (coefficient subst_coefficient)
open SpreadNeighborRebase (image input image_at subst_input axis_image)
open SpreadNeighborPlaces (multiple subst_multiple)
open SpreadNeighborKernel (body_at dot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def axis (H : Basis) (w : PTm 2) (p i z y : PTm n) :=
  let j := position H.mark p i z
  data (coefficient (transpose (negative H)) w p i (pairT j z) y) j zero j

def vector (H : Basis) (w : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  inst2 test (var 0) (axis H w (inst1 H.prime z) (inst1 H.rank z) z (sndT (var 1)))

ipra_subst axis [subst_data,subst_coefficient,subst_position]

theorem vector_at (H : Basis) (w : PTm 2) (p i z y t : PTm n)
    (h : Γ ⊢[PRAAx] size H p i z) :
    Γ ⊢[PRAAx] inst2 (vector H w) t (pairT z y) ≐ inst2 test t (axis H w p i z y) := by
  change Γ ⊢[PRAAx] Syn.subst ![t,pairT z y] (vector H w) ≐ _
  simp only [vector,subst_inst2,subst_axis,subst_inst1,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair,h.andE₁,h.andE₂] using [subst_axis,subst_inst1]

theorem applied (H : Basis) (w : PTm 2) (p i z y t : PTm n)
    (h : Γ ⊢[PRAAx] size H p i z) :
    Γ ⊢[PRAAx] inst2 (image (negative H) (vector H w)) t (input i z (pairT z y)) ≐
      inst2 (image (negative H) test) t (input i z (axis H w p i z y)) := by
  ipra_rw [image_at,image_at]
  apply sum_congr_bounded
  ipra_enter [hl] with [h] using [SpreadNeighborBasisChange.subst_size,subst_axis]
  ipra_rw [body_at,body_at,vector_at H w _ _ _ _ _ h]

theorem lift (H : Basis) (w : PTm 2) (p i z y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] size H p i z)
    (d : Γ ⊢[PRAAx] detects (transpose (negative H)) w p i (pairT (position H.mark p i z) z) y) :
    Γ ⊢[PRAAx] multiple (image (negative H) (vector H w)) w p i (input i z (pairT z y)) y one := by
  ipra_enter [ht] with [hp,h,d] using [Fermat.subst_prime,SpreadNeighborBasisChange.subst_size,
    SpreadNeighborTest.subst_detects,subst_position,subst_input]
  ipra_rw [one_mul,applied H w _ _ _ _ _ h]
  dsimp only [axis]
  ipra_rw [axis_image _ _ _ _ _ _ (inside H.mark _ _ _)]
  exact SpreadNeighborReflexive.entry _ _ _ _ _ _ _ hp d ht

#print axioms lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNegativePreimage
