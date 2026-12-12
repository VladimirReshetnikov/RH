import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSparseRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPivotRecovery

/-! Compute a positive preimage by taking the pivot coordinate
from the annihilator and undoing the other rows' correction.
Off the unit row this gives the prescribed entries, and the
remaining row is controlled by the primitive pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPositivePreimage

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SpreadNeighborBasisChange (Basis size subst_size inverse negative positive)
open SpreadNeighborGenerator (position subst_position inside payload subst_payload)
open SpreadNeighborNormalRows (correction subst_correction)
open SpreadNeighborPivotRecovery (coordinate subst_coordinate)
open SpreadNeighborPivotColumns (swap subst_swap swap_lt)
open SpreadNeighborBasisProgram (assembled)
open SpreadNeighborKernel (dot body_at annihilates)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborRebase (image input image_at subst_input)
open SpreadNeighborNormalize (two_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (H : Basis) (K : PTm 1) (u : PTm 2) (p i z y t : PTm n) :=
  let j := position H.mark p i z
  let c := coordinate H u p i z y
  sel (eqb t j) c (inst2 u (swap j (inst1 K z) t) y +
    pred (p*p)*(correction H.mark p i z t*c))

def vector (H : Basis) (K : PTm 1) (u : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  value H K u (inst1 H.prime z) (inst1 H.rank z) z (sndT (var 1)) (var 0)

def recovered (H : Basis) (K : PTm 1) (u : PTm 2) :=
  image (transpose (positive H)) (vector H K u)

ipra_subst value [sel,subst_position,subst_coordinate,subst_correction,subst_swap,subst_inst1]

variable {p i z y t : PTm n}

theorem vector_at (H : Basis) (K : PTm 1) (u : PTm 2) (y t : PTm n)
    (h : Γ ⊢[PRAAx] size H p i z) :
    Γ ⊢[PRAAx] inst2 (vector H K u) t (pairT z y) ≐ value H K u p i z y t := by
  change Γ ⊢[PRAAx] Syn.subst ![t,pairT z y] (vector H K u) ≐ _
  simp only [vector,subst_value,subst_inst1,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair,h.andE₁,h.andE₂] using [subst_value,subst_inst1]

theorem pivot_at (H : Basis) (K : PTm 1) (u : PTm 2) (y : PTm n)
    (h : Γ ⊢[PRAAx] size H p i z) :
    Γ ⊢[PRAAx] inst2 (vector H K u) (position H.mark p i z) (pairT z y) ≐
      coordinate H u p i z y :=
  (vector_at H K u _ _ h).eqTrans (sel_one (eqb_of_eq (.eqRefl _)))

theorem pairing (H : Basis) (K : PTm 1) (u : PTm 2) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] size H p i z) (g : Γ ⊢[PRAAx] inverse H p i z)
    (m : Γ ⊢[PRAAx] annihilates (transpose (negative H)) u p i
      (pairT (position H.mark p i z) z) y) :
    Γ ⊢[PRAAx] rem (dot H.row (recovered H K u) i z (input i z (pairT z y))) (p*p) ≐
      rem (dot H.row u i z y) (p*p) := by
  refine (SpreadNeighborPivotRecovery.read H (vector H K u) _ _ _ _ hp h g).eqTrans ?_
  ipra_rw [pivot_at H K u y h,SpreadNeighborPivotRecovery.pairing H u _ _ _ _ hp m]

private theorem cancel (a b q : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (a+pred q*b+b) q ≐ rem a q := by
  have pos := Common.pos_of_two_le hq
  refine (congrAp2 remF (show Γ ⊢[PRAAx] a+pred q*b+b ≐ a+q*b from ?_) (.eqRefl _)).eqTrans
    (rem_add_mul' pos)
  ipra_rw [pos,pred_succ]
  ipra_ring

theorem normal (H : Basis) (K : PTm 1) (u : PTm 2) (y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] size H p i z)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) (off : Γ ⊢[PRAAx] neg (t ≐ position H.mark p i z)) :
    Γ ⊢[PRAAx] rem (dot (vector H K u) (transpose (SpreadNeighborNormalMatrix.B H.mark))
      i (pairT z y) (pairT t (payload p i z))) (p*p) ≐
      rem (inst2 u (swap (position H.mark p i z) (inst1 K z) t) y) (p*p) := by
  ipra_rw [SpreadNeighborNormalAction.second _ _ _ _ _ _ _ ht,
    pivot_at H K u y h,vector_at H K u y t h]
  dsimp only [value]
  ipra_rw [sel_zero (eqb_of_ne off)]
  exact cancel _ _ _ (two_square hp)

theorem other (v w u : PTm 2) (P I K : PTm 1) (y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] inst1 P z ≐ p) (b : Γ ⊢[PRAAx] inst1 I z ≐ i)
    (hk : Γ ⊢[PRAAx] lt (inst1 K z) (succ i)) (ht : Γ ⊢[PRAAx] lt t (succ i))
    (off : Γ ⊢[PRAAx] neg (t ≐ inst1 K z)) :
    let H := assembled v w P I K
    Γ ⊢[PRAAx] rem (inst2 (recovered H K u) t (input i z (pairT z y))) (p*p) ≐
      rem (inst2 u t y) (p*p) := by
  intro H
  let j := position v p i z
  have h : Γ ⊢[PRAAx] size H p i z := .andI a b
  have s := normal H K u y hp h (swap_lt (inside v p i z) hk ht) (SpreadNeighborSparseRow.off j off)
  refine .eqTrans ?_ (s.eqTrans (congrAp2 remF
    (congrInst2 u (SpreadNeighborSparseRow.twice j (inst1 K z) t) (.eqRefl _)) (.eqRefl _)))
  unfold recovered
  ipra_rw [image_at,SpreadNeighborNormalAction.flip]
  refine congrAp2 remF ?_ (.eqRefl _)
  apply sum_congr_bounded
  ipra_enter [hl] with [a,b,hk,ht,off] using [subst_payload,subst_position,subst_swap,subst_inst1]
  ipra_rw [body_at,body_at,transpose_at,transpose_at]
  exact congrMul (.eqRefl _) (SpreadNeighborSparseRow.entry v w P I K _ _ _ _ a b hk ht off)

#print axioms pairing
#print axioms other

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPositivePreimage
