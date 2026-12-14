import IPRADerivations.Algebra.FiniteSeries.TowerPadding
import IPRADerivations.Core.SumSplit

/-! # Multiplication of finite tower representatives

For X^D = K the term of degree D+j folds into degree j with multiplier K.
One such carry suffices for a product of two length-D tables. We first
prove the rule with arbitrary K, then specialize it to K = pU. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem tower_eval_act (q F R S X D K A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] towerEval q F R S X D (jetAct q F R S D K A) ≐
      coeffMul q F R S K (towerEval q F R S X D A) := by
  unfold towerEval towerTail
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqSymm (fold_product _ _ _ _ _ _ _ _ _ _ pos ?_)
  ipra_enter [hi] with [hq,hF,hR,pos] using [subst_crossData,subst_jetAct,pw]
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (tower_summand _ _ _ _ _ _ _)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ pos hF) (.eqRefl _)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm).eqTrans
    (tower_summand _ _ _ _ _ _ _).eqSymm

def towerUpper (D C : PTm n) := sequence (offB jetEntry) D (pairT D C)
omit [Coefficients] in
ipra_subst towerUpper [subst_sequence]

omit [Coefficients] in
theorem tower_upper_at (D C j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (towerUpper D C) j ≐ entry C (D+j) :=
  (sequence_decode _ hj).eqTrans ((inst2_offB_pair _ _ _ _).eqTrans (jet_entry _ _))

theorem tower_eval_upper (q F R S X D C : PTm n) :
    Γ ⊢[PRAAx] towerEval q F R S X D (towerUpper D C) ≐ towerTail q F R S X D D C := by
  unfold towerEval towerTail
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_crossData,subst_towerUpper]
  refine (tower_summand _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (tower_body_at _ _ _ _ _ _ _ _).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (tower_upper_at _ _ _ hj)

def towerFold (q F R S D K C : PTm n) :=
  jetAdd q F D C (jetAct q F R S D K (towerUpper D C))
omit [Coefficients] in
ipra_subst towerFold [subst_jetAdd,subst_jetAct,subst_towerUpper]

theorem tower_fold_at (q F R S D K C j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (towerFold q F R S D K C) j ≐
      coeffAdd q F (entry C j) (coeffMul q F R S K (entry C (D+j))) := by
  refine (jet_add_at _ _ _ _ _ _ hj).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  exact (jet_act_at _ _ _ _ _ _ _ _ hj).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (tower_upper_at _ _ _ hj))

theorem tower_eval_fold (q F R S X D K C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ K) :
    Γ ⊢[PRAAx] towerEval q F R S X D (towerFold q F R S D K C) ≐
      towerEval q F R S X (D+D) C := by
  refine (tower_eval_add _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  refine Prf.eqTrans (sum_congr _ _ (.eqRefl _) ?_) (tower_eval_split _ _ _ _ _ _ _ _ hq hF hR).eqSymm
  exact (tower_eval_act _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (mul_pair_congr _ _ _ _ root.eqSymm (tower_eval_upper _ _ _ _ _ _ _))

def towerMul (q F R S p D U A B : PTm n) :=
  towerFold q F R S D (coeffScale q F p U) (towerConvolution q F R S D A B)
omit [Coefficients] in
ipra_subst towerMul [subst_towerFold,subst_coeffScale,subst_towerConvolution]

theorem tower_mul_at (q F R S p D U A B j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    let C := towerConvolution q F R S D A B
    Γ ⊢[PRAAx] entry (towerMul q F R S p D U A B) j ≐
      coeffAdd q F (entry C j) (coeffMul q F R S (coeffScale q F p U) (entry C (D+j))) :=
  tower_fold_at _ _ _ _ _ _ _ _ hj

theorem tower_eval_mul (q F R S X p D U A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U) :
    Γ ⊢[PRAAx] towerEval q F R S X D (towerMul q F R S p D U A B) ≐
      coeffMul q F R S (towerEval q F R S X D A) (towerEval q F R S X D B) :=
  (tower_eval_fold _ _ _ _ _ _ _ _ hq hF hR root).eqTrans
    (tower_eval_convolution _ _ _ _ _ _ _ _ hq hF hR)

#print axioms tower_eval_act
#print axioms tower_upper_at
#print axioms tower_eval_upper
#print axioms tower_fold_at
#print axioms tower_eval_fold
#print axioms tower_mul_at
#print axioms tower_eval_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
