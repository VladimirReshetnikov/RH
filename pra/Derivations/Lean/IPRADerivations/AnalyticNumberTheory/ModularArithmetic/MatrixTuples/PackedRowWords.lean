import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRows

/-! # Constructing a residue matrix from a program for its row words -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_lt word_ext)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d i j z : PTm n}

private def readRow (f : PTm 2) : PTm 3 :=
  digit (fstT (var 2)) (inst2 f (var 1) (sndT (var 2))) (var 0)

def fromRows (f : PTm 2) (p m d z : PTm n) := pack (readRow f) p m d (pairT p z)

ipra_subst fromRows [subst_pack]

theorem row_digit (A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit p (row p m d A i) j ≐ entry p m A i j := by
  refine Prf.eqTrans ?_ (row_at _ hp hi hj)
  unfold entry
  ipra_rw [zero_mul,zero_add] using [subst_digit]

theorem fromRows_lt (f : PTm 2) (m d z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (fromRows f p m d z) (size p m d) := pack_lt _ _ _ _ hp

theorem fromRows_entry (f : PTm 2) (z : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p m (fromRows f p m d z) i j ≐ digit p (inst2 f i z) j := by
  have e : Γ ⊢[PRAAx] inst3 (readRow f) j i (pairT p z) ≐ digit p (inst2 f i z) j := by
    change Γ ⊢[PRAAx] Syn.subst ![j,i,pairT p z] (readRow f) ≐ _
    simp only [readRow,subst_digit,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    ipra_rw [fst_pair,snd_pair] using [subst_digit,subst_inst2]
  exact (pack_at _ _ hp hi hj).eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans
    (rem_of_lt (Common.pos_of_one_le hp) (coef_lt _ _ _ hp)))

theorem fromRows_at (f : PTm 2) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) (hb : Γ ⊢[PRAAx] lt (inst2 f i z) (pw p d)) :
    Γ ⊢[PRAAx] row p m d (fromRows f p m d z) i ≐ inst2 f i z := by
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      digit (Syn.shift p) (Syn.shift (row p m d (fromRows f p m d z) i)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (inst2 f i z)) (var 0)) := by
    ipra_enter [hj] with [hp,hi] using [subst_digit,subst_row,subst_fromRows,subst_inst2]
    exact (row_digit _ hp hi hj).eqTrans (fromRows_entry _ _ hp hi hj)
  exact word_ext hp (row_lt _ _ _ _ hp) hb (e.allOpen.wk.impE .hyp0)

#print axioms fromRows_entry
#print axioms fromRows_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
