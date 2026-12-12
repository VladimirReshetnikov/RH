import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisChange

/-! Produce a sparse change of coordinates for a primitive row.

Swap the chosen unit column k with the requested pivot j. Add a
multiple of the kth coordinate vector to each swapped column so
the original row evaluates to the jth coordinate row modulo p².
The column of index j then reduces to a unit multiple of e_k.
The chart needs just the row identity proved below. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPivotColumns

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SpreadNeighborTest (test data subst_data dot_at)
open SpreadNeighborKernel (dot body_at)
open SpreadNeighborNormalize (inverse subst_inverse two_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def swap (j k t : PTm n) := sel (eqb t j) k (sel (eqb t k) j t)

def adjust (a b u q : PTm n) := rem (inverse u q * (b + pred q*a)) q

def column (w : PTm 2) (p j k z t : PTm n) :=
  let h := swap j k t
  data one h (adjust (inst2 w h z) (eqb j t) (inst2 w k z) (p*p)) k

def matrix (w : PTm 2) (P J K : PTm 1) : PTm 2 :=
  let z := sndT (var 1)
  inst2 test (var 0) (column w (inst1 P z) (inst1 J z) (inst1 K z) z (fstT (var 1)))

ipra_subst swap [sel]
ipra_subst adjust [subst_inverse]
ipra_subst column [subst_data,subst_swap,subst_adjust]

variable {p i j k t z a b u q : PTm n}

theorem swap_lt (hj : Γ ⊢[PRAAx] lt j (succ i)) (hk : Γ ⊢[PRAAx] lt k (succ i))
    (ht : Γ ⊢[PRAAx] lt t (succ i)) : Γ ⊢[PRAAx] lt (swap j k t) (succ i) := by
  unfold swap
  ipra_rcases eq_or_ne t j as hit | miss with [hj,hk,ht]
  · ipra_rw [sel_one (eqb_of_eq hit)]
    exact hk
  ipra_rw [sel_zero (eqb_of_ne miss)]
  ipra_rcases eq_or_ne t k as hit | miss with [hj,ht]
  · ipra_rw [sel_one (eqb_of_eq hit)]
    exact hj
  · ipra_rw [sel_zero (eqb_of_ne miss)]
    exact ht

theorem corrected (a b : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] rem (one*a + adjust a b u q*u) q ≐ rem b q := by
  have pos := Common.pos_of_two_le hq
  ipra_rw [one_mul,mul_comm (adjust a b u q) u]
  refine (rem_add_congr pos (.eqRefl _) (PowerResidue.res_spec (b := b+pred q*a) hq hu)).eqTrans ?_
  refine (congrAp2 remF (show Γ ⊢[PRAAx] a+(b+pred q*a) ≐ b+q*a from ?_) (.eqRefl _)).eqTrans
    (rem_add_mul' pos)
  ipra_rw [pos,pred_succ]
  ipra_ring

theorem matrix_at (w : PTm 2) (P J K : PTm 1) (z t l : PTm n) :
    Γ ⊢[PRAAx] inst2 (matrix w P J K) l (pairT t z) ≐
      inst2 test l (column w (inst1 P z) (inst1 J z) (inst1 K z) z t) := by
  change Γ ⊢[PRAAx] Syn.subst ![l,pairT t z] (matrix w P J K) ≐ _
  simp only [matrix,subst_inst2,subst_column,subst_inst1,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_column,subst_inst1]

theorem applied (w : PTm 2) (P J K : PTm 1) (i z t : PTm n) :
    Γ ⊢[PRAAx] dot (matrix w P J K) w i (pairT t z) z ≐
      dot w test i z (column w (inst1 P z) (inst1 J z) (inst1 K z) z t) := by
  apply sum_congr_bounded
  ipra_enter [hl] using [subst_column,subst_inst1]
  ipra_rw [body_at,body_at,matrix_at,mul_comm]

theorem action (w : PTm 2) (P J K : PTm 1) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] inst1 P z ≐ p) (f : Γ ⊢[PRAAx] inst1 J z ≐ j)
    (g : Γ ⊢[PRAAx] inst1 K z ≐ k) (hj : Γ ⊢[PRAAx] lt j (succ i))
    (hk : Γ ⊢[PRAAx] lt k (succ i)) (ht : Γ ⊢[PRAAx] lt t (succ i))
    (hu : Γ ⊢[PRAAx] gcd (inst2 w k z) (p*p) ≐ one) :
    Γ ⊢[PRAAx] rem (dot (matrix w P J K) w i (pairT t z) z) (p*p) ≐ rem (eqb j t) (p*p) := by
  ipra_rw [applied,e,f,g] using [SpreadNeighborKernel.subst_dot,subst_column]
  dsimp only [column]
  ipra_rw [dot_at w i z one _ _ _ (swap_lt hj hk ht) hk]
  exact corrected _ _ (two_square hp) hu

#print axioms action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPivotColumns
