import IPRADerivations.Algebra.FiniteSeries.Folds

/-! # Induction by diagonals for finite triangular sums -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def triData (q F x m : PTm n) := pairT (pairT q F) (pairT x m)
omit [Coefficients] in
ipra_subst triData

def triBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  coeffSum f (fstT a) (sndT a) (succ (monus (sndT b) (var 0))) (pairT (var 0) (fstT b))

theorem tri_at (f : PTm 2) (q F x m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (triBody f) i (triData q F x m) ≐
      coeffSum f q F (succ (monus m i)) (pairT i x) := by
  ipra_eval [triBody,triData,subst_coeffSum]

def diagonal (f : PTm 2) : PTm 2 :=
  let b := sndT (var 1)
  inst2 f (monus (sndT b) (var 0)) (pairT (var 0) (fstT b))

omit [Coefficients] in
theorem diagonal_at (f : PTm 2) (q F x m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (diagonal f) i (triData q F x m) ≐ inst2 f (monus m i) (pairT i x) := by
  ipra_eval [diagonal,triData,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT q F) (pairT x m)
  exact congrInst2 f (congrMonus data.sndE (.eqRefl i)) (congrPairT (.eqRefl i) data.fstE)

def triangle (f : PTm 2) (q F x m : PTm n) :=
  coeffSum (triBody f) q F (succ m) (triData q F x m)
omit [Coefficients] in
ipra_subst triangle [subst_coeffSum,subst_triData]

private theorem tri_inner (f : PTm 2) (q F x m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] inst2 (triBody f) i (triData q F x (succ m)) ≐
      coeffAdd q F (inst2 (triBody f) i (triData q F x m))
        (inst2 (diagonal f) i (triData q F x (succ m))) := by
  refine (tri_at _ _ _ _ _ _).eqTrans ((coeff_sum_succ _ _ _ _ _).eqTrans ?_)
  refine sum_congr _ _ (Prf.eqTrans ?_ (tri_at _ _ _ _ _ _).eqSymm) (diagonal_at _ _ _ _ _ _).eqSymm
  ipra_rw [Common.monus_succ_of_le (Common.le_of_lt_succ hi)] using [subst_coeffSum]

private theorem tri_boundary (f : PTm 2) (q F x m : PTm n) :
    Γ ⊢[PRAAx] inst2 (triBody f) m (triData q F x m) ≐
      coeffAdd q F (coeffZero q F) (inst2 (diagonal f) m (triData q F x m)) := by
  refine (tri_at _ _ _ _ _ _).eqTrans ((coeff_sum_succ _ _ _ _ _).eqTrans ?_)
  refine sum_congr _ _ ?_ (diagonal_at _ _ _ _ _ _).eqSymm
  ipra_rw [monus_self] using [subst_coeffSum]
  exact coeff_sum_zero _ _ _ _

theorem triangle_zero_general (f : PTm 2) (q F x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] triangle f q F x zero ≐
      coeffSum (diagonal f) q F (succ zero) (triData q F x zero) := by
  refine (coeff_sum_succ (triBody f) _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (empty_add_fold _ _ _ _ _ hq))
  refine sum_congr _ _ (coeff_sum_zero _ _ _ _) ?_
  exact (tri_boundary f _ _ _ _).eqTrans
    ((sum_congr _ _ (coeff_sum_zero _ _ _ _).eqSymm (.eqRefl _)).eqTrans
      (coeff_sum_succ _ _ _ _ _).eqSymm)

theorem triangle_succ_general (f : PTm 2) (q F x m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] triangle f q F x (succ m) ≐
      coeffAdd q F (triangle f q F x m)
        (coeffSum (diagonal f) q F (succ (succ m)) (triData q F x (succ m))) := by
  let y := triData q F x (succ m)
  have inside : Γ ⊢[PRAAx] coeffSum (triBody f) q F (succ m) y ≐
      coeffAdd q F (triangle f q F x m) (coeffSum (diagonal f) q F (succ m) y) := by
    unfold y triangle
    refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
    ipra_enter [hi] using [subst_triData]
    exact tri_inner _ _ _ _ _ _ hi
  refine (coeff_sum_succ (triBody f) q F (succ m) y).eqTrans ?_
  refine (sum_congr _ _ inside (tri_boundary f q F x (succ m))).eqTrans ?_
  refine (add_assoc_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  refine (add_assoc_vec _ _ _ _ _ hq).eqSymm.eqTrans (Prf.eqTrans ?_
    (coeff_sum_succ _ _ _ _ _).eqSymm)
  exact sum_congr _ _ ((add_comm_vec _ _ _ _).eqTrans (empty_add_fold _ _ _ _ _ hq)) (.eqRefl _)

def diagonalSum (f : PTm 2) (q F x m : PTm n) :=
  coeffSum (diagonal f) q F (succ m) (triData q F x m)
omit [Coefficients] in
ipra_subst diagonalSum [subst_coeffSum,subst_triData]

def diagonalsAgree (f g : PTm 2) (q F x y : PTm n) :=
  Fm.all (diagonalSum f (Syn.shift q) (Syn.shift F) (Syn.shift x) (var 0) ≐
    diagonalSum g (Syn.shift q) (Syn.shift F) (Syn.shift y) (var 0))
omit [Coefficients] in
ipra_subst diagonalsAgree [subst_diagonalSum,Syn.subst_shift,Syn.shift_subst]

theorem triangle_by_diagonal (f g : PTm 2) (q F x y m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] diagonalsAgree f g q F x y) :
    Γ ⊢[PRAAx] triangle f q F x m ≐ triangle g q F y m := by
  ipra_induct m using [subst_triangle]
  · ipra_specialize h at zero as h0 using [diagonalsAgree,subst_diagonalSum]
    exact (triangle_zero_general f _ _ _ hq).eqTrans
      (h0.eqTrans (triangle_zero_general g _ _ _ hq).eqSymm)
  · ipra_step [ih] with [hq,h] using [subst_triangle,subst_diagonalsAgree]
    ipra_scope i sh Δ shifting [q,F,x,y]
    have hd : Δ ⊢[PRAAx] diagonalSum f q' F' x' (succ i) ≐ diagonalSum g q' F' y' (succ i) := by
      ipra_specialize h at (succ i) as e using [diagonalsAgree,subst_diagonalSum]
      exact e
    exact (triangle_succ_general f _ _ _ _ hq).eqTrans
      ((sum_congr _ _ ih hd).eqTrans (triangle_succ_general g _ _ _ _ hq).eqSymm)

#print axioms tri_at
#print axioms diagonal_at
#print axioms triangle_zero_general
#print axioms triangle_succ_general
#print axioms triangle_by_diagonal

end LeanProofs.IPRA.Algebra.FiniteSeries
