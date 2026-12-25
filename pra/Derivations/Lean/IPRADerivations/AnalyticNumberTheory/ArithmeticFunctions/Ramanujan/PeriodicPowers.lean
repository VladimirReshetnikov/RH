import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ResidueSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimePowerProjections
import IPRADerivations.Foundations.SingleIndexSums

/-! # Ramanujan weights annihilate powers of smaller period

Group the powers by exponent modulo F. The two natural parts of the
Ramanujan sum have equal mass on every fiber when F properly divides P. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PowerTest

open_ipra exports
open LeanProofs.IPRA.Foundations.NaturalGram
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_sum_congr)
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_weight_at)
open ModularArithmetic.CoprimePowerProjections (power_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B P F d M c : PTm n}

def powers : PTm 2 := pw (var 1) (var 0)

def value (f : PTm 2) (B P : PTm n) := dot f powers P P B
ipra_subst value [subst_dot]

theorem powers_at (B i : PTm n) : inst2 powers i B = pw B i := by
  simp [powers,inst2,pw]

private def table : PTm 3 :=
  eqb (rem (var 0) (fstT (var 2))) (var 1) * pw (sndT (var 2)) (var 1)

private theorem table_at (B F i j : PTm n) :
    Γ ⊢[PRAAx] inst3 table i j (pairT F B) ≐ eqb (rem i F) j * pw B j := by
  ipra_eval! [table]

private theorem row (B i : PTm n) (hf : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] inst2 (oB table) i (pairT F (pairT F B)) ≐ pw B (rem i F) := by
  have hi := (div_mod_at (x := i) (Common.pos_of_one_le hf)).andE₂
  rw [← powers_at B (rem i F)]
  refine (oB_at _ _ _ _).eqTrans (sum_weight_at _ powers hi ?_)
  ipra_enter [_hj]
  rw [powers_at]
  exact (row_at _ _ _ _).eqTrans (table_at _ _ _ _)

private theorem column (f : PTm 2) (B P : PTm n) (hc : Γ ⊢[PRAAx] lt c F) :
    Γ ⊢[PRAAx] dot f (colB table) P P (pairT c (pairT F B)) ≐
      pw B c * dot residueMask f P (pairT F c) P := by
  have small := (Division.div_mod_of_lt
    (Common.pos_of_one_le (le_trans (Common.one_le_succ c) hc)) hc).andE₂
  unfold dot
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [small]
  ipra_rw [terms_at, col_at, table_at, terms_at, residue_at, small]
  ipra_ring

private theorem balanced (hp : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] P ≐ d*F) (hd : Γ ⊢[PRAAx] le two d) (c : PTm n) :
    Γ ⊢[PRAAx] dot residueMask samples.pos P (pairT F c) P ≐
      dot residueMask samples.neg P (pairT F c) P := by
  have h := ZT.toZ_eq (residue_sum (Common.pos_of_one_le hp) e hd c)
  rw [toZ_signedDot_ofNat, ZT.toZ_ofNat, Q.mk_zero, map_zero] at h
  exact deriveNat (sub_eq_zero.mp h)

private theorem group (f : PTm 2) (P : PTm n) (hf : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] le two M) (period : Γ ⊢[PRAAx] rem (pw B F) M ≐ one) :
    Γ ⊢[PRAAx] rem (value f B P) M ≐ rem (dot f (oB table) P P (pairT F (pairT F B))) M := by
  refine rem_sum_congr _ _ (Common.pos_of_two_le hm) ?_
  ipra_enter [_hi] with [hf,hm,period]
  ipra_rw [terms_at, terms_at, row _ _ hf]
  rw [powers_at]
  exact Division.rem_mul_congr_all (.eqRefl _) (power_congr hm period
    (Division.div_mod_of_lt (Common.pos_of_one_le hf)
      (div_mod_at (Common.pos_of_one_le hf)).andE₂).andE₂.eqSymm)

theorem periodic (hp : Γ ⊢[PRAAx] le one P) (hf : Γ ⊢[PRAAx] le one F)
    (e : Γ ⊢[PRAAx] P ≐ d*F) (hd : Γ ⊢[PRAAx] le two d)
    (hm : Γ ⊢[PRAAx] le two M) (period : Γ ⊢[PRAAx] rem (pw B F) M ≐ one) :
    Γ ⊢[PRAAx] rem (value samples.pos B P) M ≐ rem (value samples.neg B P) M := by
  refine (group _ P hf hm period).eqTrans
    ((rem_of_eq ?_).eqTrans (group _ P hf hm period).eqSymm)
  refine (sum_columns _ _ _ _ _ _).eqTrans
    (Prf.eqTrans (sum_congr_bounded _ _ _ _ _ ?_) (sum_columns _ _ _ _ _ _).eqSymm)
  ipra_enter [hc] with [hp,e,hd]
  exact (column_dot _ _ _ _ _ _).eqTrans ((column _ _ _ hc).eqTrans
    ((congrMul (.eqRefl _) (balanced hp e hd _)).eqTrans
      ((column _ _ _ hc).eqSymm.eqTrans (column_dot _ _ _ _ _ _).eqSymm)))

#print axioms subst_value
#print axioms powers_at
#print axioms periodic

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PowerTest
