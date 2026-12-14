import IPRADerivations.Algebra.FiniteSeries.JetMap
import IPRADerivations.Foundations.SequenceEntries

/-! # Descent of finite jet sums by a linear map

The coefficient map j back to the base preserves zero and addition.
It need only respect products in which the right factor comes from
the base via f. In particular j need not send the unit to the unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def linearMul (f j : PTm 2) (q F R S J r s x y B A : PTm n) :=
  inst2 j (coeffMul q J r s B (inst2 f A x)) y ≐ coeffMul q F R S (inst2 j B y) A
omit [Coefficients] in
ipra_subst linearMul [subst_inst2,subst_coeffMul]

def coeffLinear (f j : PTm 2) (q F R S J r s x y : PTm n) :=
  inst2 j (coeffZero q J) y ≐ coeffZero q F ⋏
  Fm.all (Fm.all (homAdd j (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift J))
    (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift y))
    (var 1) (var 0))) ⋏
  Fm.all (Fm.all (linearMul f j (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
    (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift J))
    (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift x))
    (Syn.shift (Syn.shift y)) (var 1) (var 0)))
omit [Coefficients] in
ipra_subst coeffLinear [subst_inst2,subst_coeffZero,subst_homAdd,subst_linearMul,
  Syn.subst_shift,Syn.shift_subst]

theorem coeff_linear_add (f j : PTm 2) (q F R S J r s x y A B : PTm n)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y) :
    Γ ⊢[PRAAx] inst2 j (coeffAdd q J A B) y ≐ coeffAdd q F (inst2 j A y) (inst2 j B y) := by
  have law := lin.andE₂.andE₁
  change Γ ⊢[PRAAx] homAdd j q J q F y A B
  ipra_elims law at [A,B] using [subst_homAdd]

theorem coeff_linear_mul (f j : PTm 2) (q F R S J r s x y B A : PTm n)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y) :
    Γ ⊢[PRAAx] inst2 j (coeffMul q J r s B (inst2 f A x)) y ≐ coeffMul q F R S (inst2 j B y) A := by
  have law := lin.andE₂.andE₂
  change Γ ⊢[PRAAx] linearMul f j q F R S J r s x y B A
  ipra_elims law at [B,A] using [subst_linearMul]

theorem jet_linear_zero (f j : PTm 2) (q F R S J r s x y N : PTm n)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y) :
    Γ ⊢[PRAAx] jetMap j N y (jetZero q J N) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [lin] using [subst_coeffLinear,subst_jetMap,subst_jetZero]
  refine (jet_map_at j _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hi).eqSymm)
  exact (congrInst2 j (jet_zero_at _ _ _ _ hi) (.eqRefl _)).eqTrans lin.andE₁

theorem jet_linear_add (f j : PTm 2) (q F R S J r s x y N A B : PTm n)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y) :
    Γ ⊢[PRAAx] jetMap j N y (jetAdd q J N A B) ≐ jetAdd q F N (jetMap j N y A) (jetMap j N y B) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [lin] using [subst_coeffLinear,subst_jetMap,subst_jetAdd]
  refine (jet_map_at j _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (congrInst2 j (jet_add_at _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (coeff_linear_add _ _ _ _ _ _ _ _ _ _ _ _ _ lin).eqTrans
    (sum_congr _ _ (jet_map_at j _ _ _ _ hi).eqSymm (jet_map_at j _ _ _ _ hi).eqSymm)

theorem jet_linear_sum (f j g u : PTm 2) (q F R S J r s x y N m v z : PTm n)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetMap j (Syn.shift N) (Syn.shift y) (inst2 g (var 0) (Syn.shift v)) ≐
        inst2 u (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] jetMap j N y (jetSum g q J N m v) ≐ jetSum u q F N m z := by
  ipra_induct_upto m using [subst_jetMap,subst_jetSum]
  · refine (jet_map_congr j _ _ (jet_sum_zero g q J N v)).eqTrans ?_
    exact (jet_linear_zero _ _ _ _ _ _ _ _ _ _ _ _ lin).eqTrans (jet_sum_zero u q F N z).eqSymm
  · ipra_step [ih,hi] with [lin] using [subst_coeffLinear,subst_jetMap,subst_jetSum]
    refine (jet_map_congr j _ _ (jet_sum_succ g _ _ _ _ _)).eqTrans
      (Prf.eqTrans ?_ (jet_sum_succ u _ _ _ _ _).eqSymm)
    exact (jet_linear_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ lin).eqTrans
      (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi))

theorem jet_linear_act (f j : PTm 2) (q F R S J r s x y N B A : PTm n)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y) :
    Γ ⊢[PRAAx] jetMap j N y (jetAct q J r s N B (jetMap f N x A)) ≐
      jetAct q F R S N (inst2 j B y) A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [lin] using [subst_coeffLinear,subst_jetMap,subst_jetAct,subst_inst2]
  refine (jet_map_at j _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (congrInst2 j (jet_act_at _ _ _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (congrInst2 j (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_map_at f _ _ _ _ hi)) (.eqRefl _)).eqTrans
    (coeff_linear_mul _ _ _ _ _ _ _ _ _ _ _ _ _ lin)

#print axioms subst_linearMul
#print axioms subst_coeffLinear
#print axioms coeff_linear_add
#print axioms coeff_linear_mul
#print axioms jet_linear_zero
#print axioms jet_linear_add
#print axioms jet_linear_sum
#print axioms jet_linear_act

end LeanProofs.IPRA.Algebra.FiniteSeries
