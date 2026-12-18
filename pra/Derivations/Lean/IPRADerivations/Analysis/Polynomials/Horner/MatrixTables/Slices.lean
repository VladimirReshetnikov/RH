import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Columns

/-!
# Extracting quotients and divided differences

Reading backwards along time in the first row gives the coefficients
of the successive quotients. Reading the final table gives consecutive
divided differences. In particular, column one is right Horner evaluation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open RationalBlockTriangular (zeroMat matAdd matAdd_zero_left matMul_zero_left subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixAverages (sub_of_sum)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y : PTm 2} {m N y i r : PTm n}

def quotient (A Y : PTm 2) (m N x y r i : PTm n) :=
  term A Y m N x y (monus N i) zero r
ipra_subst quotient [subst_term]

def divided (A Y : PTm 2) (m N x y r i : PTm n) :=
  term A Y m N x y (succ N) i (succ r)
ipra_subst divided [subst_term]

def horner (A Y : PTm 2) (m N x y i t : PTm n) :=
  term A Y m N x y (succ t) i one
ipra_subst horner [subst_term]

private theorem first_time (A Y : PTm 2) (m x y : PTm n)
    (hi : Γ ⊢[PRAAx] le i N) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] matEq (term A Y m N x y one i (succ r)) (zeroMat m m) m m := by
  ipra_rw [term_succ A Y m x y zero hi hr,term_zero A Y m x y hi (le_of_lt hr),
    term_zero A Y m x y hi hr] using [subst_matEq,subst_matAdd,subst_matMul]
  exact matEq_trans (matAdd_zero_left _ _ _) (matMul_zero_left _ _ _ _)

theorem horner_zero (A Y : PTm 2) (m x y : PTm n)
    (hi : Γ ⊢[PRAAx] le i N) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] matEq (horner A Y m N x y i zero) (zeroMat m m) m m :=
  first_time A Y m x y (r := zero) hi hN

theorem horner_step (A Y : PTm 2) (m x y t : PTm n)
    (hi : Γ ⊢[PRAAx] le i N) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] horner A Y m N x y i (succ t) ≐
      matAdd (inst2 A (pred (monus N t)) x)
        (matMul (horner A Y m N x y i t) (inst2 Y i y) m m m) m m := by
  unfold horner
  refine Prf.eqTrans (term_succ A Y m x y (succ t) (q := zero) hi hN) ?_
  ipra_rw [term_base A Y m x y t hi,add_zero] using [subst_matAdd,subst_matMul,subst_inst2]

theorem quotient_initial (A Y : PTm 2) (m x y : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] quotient A Y m N x y zero i ≐ inst2 A i x := by
  unfold quotient
  ipra_rw [Common.monus_succ_of_lt hi] using [subst_term]
  refine Prf.eqTrans (term_base _ _ _ _ _ _ (zero_le _)) ?_
  ipra_rw [Common.monus_monus_of_le hi,pred_succ] using [subst_inst2]

theorem quotient_terminal (A Y : PTm 2) (m x y : PTm n) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] matEq (quotient A Y m N x y (succ r) (pred N)) (zeroMat m m) m m := by
  have hN := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hr)
  have e : Γ ⊢[PRAAx] N ≐ pred N + one := hN.eqTrans (by ipra_ring)
  unfold quotient
  ipra_rw [Common.monus_of_eq e] using [subst_matEq,subst_term]
  exact first_time _ _ _ _ _ (zero_le _) hr

theorem quotient_next (A Y : PTm 2) (m x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] matEq (quotient A Y m N x y r (succ i))
      (matSub (quotient A Y m N x y (succ r) i)
        (matMul (quotient A Y m N x y (succ r) (succ i)) (inst2 Y r y) m m m) m m) m m := by
  refine sub_of_sum ?_
  unfold quotient
  ipra_rw [Common.monus_succ_of_lt hi,term_succ A Y m x y (monus N (succ i)) (zero_le _) hr,
    zero_add] using [subst_matEq,subst_term,subst_matAdd,subst_matMul,subst_inst2]
  exact matEq_refl _ _ _

theorem quotient_remainder (A Y : PTm 2) (m x y : PTm n) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] matEq (quotient A Y m N x y r zero)
      (matSub (divided A Y m N x y r zero)
        (matMul (quotient A Y m N x y (succ r) zero) (inst2 Y r y) m m m) m m) m m := by
  refine sub_of_sum ?_
  unfold quotient divided
  ipra_rw [monus_zero,term_succ A Y m x y N (zero_le _) hr,zero_add] using
    [subst_matEq,subst_term,subst_matAdd,subst_matMul,subst_inst2]
  exact matEq_refl _ _ _

theorem divided_next (A : PTm 2) (x : PTm n) (c : Γ ⊢[PRAAx] commuting Y m N y i)
    (hi : Γ ⊢[PRAAx] lt i N) (hr : Γ ⊢[PRAAx] lt (succ r) N) :
    Γ ⊢[PRAAx] matEq (matMul (divided A Y m N x y (succ r) i)
      (matSub (inst2 Y i y) (inst2 Y (i+succ r) y) m m) m m m)
      (matSub (divided A Y m N x y r i) (divided A Y m N x y r (succ i)) m m) m m :=
  term_adjacent A x (succ N) c hi hr

#print axioms horner_zero
#print axioms horner_step
#print axioms quotient_initial
#print axioms quotient_terminal
#print axioms quotient_next
#print axioms quotient_remainder
#print axioms divided_next

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
