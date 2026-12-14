import IPRADerivations.Algebra.FiniteSeries.TowerEvaluation

/-! # Linearity and vanishing for bounded tower evaluation

Input rows may be unreduced codes. Multiplication by a power of X
already absorbs the reduction by the scalar one. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem tower_summand (q F R S X A j : PTm n) :
    Γ ⊢[PRAAx] inst2 towerBody j (crossData q F R S X A zero) ≐
      coeffMul q F R S (coeffPower q F R S X j) (entry A j) :=
  (tower_body_at _ _ _ _ _ _ _ _).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (entry_congr (.eqRefl _) (zero_add _)))

private theorem tower_reduce (q F R S X A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S X A ≐ coeffMul q F R S X (coeffScale q F one A) :=
  (one_product _ _ _ _ _ _ hq).eqSymm.eqTrans (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm

theorem tower_eval_add (q F R S X D A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] towerEval q F R S X D (jetAdd q F D A B) ≐
      coeffAdd q F (towerEval q F R S X D A) (towerEval q F R S X D B) := by
  unfold towerEval towerTail
  refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hj] with [hq] using [subst_crossData,subst_jetAdd]
  refine (tower_summand _ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_add_at _ _ _ _ _ _ hj)).eqTrans ?_
  exact (mul_add_vec _ _ _ _ _ _ _ hq).eqTrans
    (sum_congr _ _ (tower_summand _ _ _ _ _ _ _).eqSymm (tower_summand _ _ _ _ _ _ _).eqSymm)

theorem tower_eval_scale (q F R S X D a A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] towerEval q F R S X D (jetScale q F D a A) ≐
      coeffScale q F a (towerEval q F R S X D A) := by
  unfold towerEval towerTail
  refine Prf.eqSymm (fold_scale _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hj] with [hq,hF] using [subst_crossData,subst_jetScale]
  refine Prf.eqSymm ((tower_summand _ _ _ _ _ _ _).eqTrans ?_)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_scale_at _ _ _ _ _ _ hj)).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans
    (scalar_right_congr _ _ _ (tower_summand _ _ _ _ _ _ _).eqSymm)

theorem tower_eval_scale_rows (q F R S X D a A H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift A) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift a) (entry (Syn.shift H) (var 0)))) :
    Γ ⊢[PRAAx] towerEval q F R S X D A ≐ coeffScale q F a (towerEval q F R S X D H) := by
  unfold towerEval towerTail
  refine Prf.eqSymm (fold_scale _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hj] with [hq,hF] using [subst_crossData]
  refine Prf.eqSymm ((tower_summand _ _ _ _ _ _ _).eqTrans ?_)
  refine (tower_reduce _ _ _ _ _ _ hq hF).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (rows.allOpen.wk.impE hj)).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans
    (scalar_right_congr _ _ _ (tower_summand _ _ _ _ _ _ _).eqSymm)

private def towerRowsZero (q F D A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift A) (var 0)) ≐
      coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst towerRowsZero [subst_entry,subst_coeffScale,subst_coeffZero,Syn.subst_shift,Syn.shift_subst]

theorem tower_tail_vanish (q F R S X I m D A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (bound : Γ ⊢[PRAAx] le (I+m) D)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift A) (var 0)) ≐
        coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] towerTail q F R S X I m A ≐ coeffZero q F := by
  change Γ ⊢[PRAAx] towerRowsZero q F D A at rows
  unfold towerTail
  refine fold_zero _ _ _ _ _ ?_
  ipra_enter [hj] with [hq,hF,bound,rows] using [subst_crossData,subst_towerRowsZero]
  ipra_scope j sh Δ shifting [I,D]
  have hit : Δ ⊢[PRAAx] lt (I'+j) D' :=
    le_trans (le_congr (add_succ _ _) (.eqRefl _) (add_le_add₂ (le_refl _) hj)) bound
  ipra_specialize rows at (I'+j) as vanish with [hit] using [towerRowsZero,subst_entry,subst_coeffScale,subst_coeffZero]
  refine (tower_body_at _ _ _ _ _ _ _ _).eqTrans ((tower_reduce _ _ _ _ _ _ hq hF).eqTrans ?_)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) vanish).eqTrans (empty_product _ _ _ _ _)

theorem tower_eval_vanish (q F R S X D A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift A) (var 0)) ≐
        coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] towerEval q F R S X D A ≐ coeffZero q F :=
  tower_tail_vanish _ _ _ _ _ _ _ _ _ hq hF (le_congr (zero_add _).eqSymm (.eqRefl _) (le_refl _)) rows

#print axioms tower_summand
#print axioms tower_eval_add
#print axioms tower_eval_scale
#print axioms tower_eval_scale_rows
#print axioms tower_tail_vanish
#print axioms tower_eval_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
