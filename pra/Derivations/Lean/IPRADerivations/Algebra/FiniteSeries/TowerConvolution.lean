import IPRADerivations.Algebra.FiniteSeries.BoundedTriangleProduct
import IPRADerivations.Algebra.FiniteSeries.RescaleProduct
import IPRADerivations.Algebra.FiniteSeries.TowerKernel
import IPRADerivations.Algebra.FiniteSeries.UpperBound

/-! # Evaluating a finite Cauchy product at an arbitrary coefficient

Unlike substitution of a series of positive order, evaluation at X
requires all diagonals of the product. A finite support bound on each
input certifies that the chosen product length includes all of them. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem tower_fold_bound (q F R S X N A a : PTm n) (ha : Γ ⊢[PRAAx] jetBound q F N A a) :
    Γ ⊢[PRAAx] foldBound towerBody q F N (crossData q F R S X A zero) a := by
  unfold jetBound at ha
  unfold foldBound
  ipra_enter [hi,cut] using [subst_crossData]
  refine (tower_summand _ _ _ _ _ _ _).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) ((ha.allOpen.wk2.impE hi).impE cut)).eqTrans
    (empty_product _ _ _ _ _)

theorem tower_diagonal (q F R S X N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] inst2 towerBody m (crossData q F R S X (jetMul q F R S N A B) zero) ≐
      cauchy towerBody towerBody q F R S (crossData q F R S X A zero) (crossData q F R S X B zero) m := by
  refine (tower_summand _ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  unfold cauchy
  refine fold_product _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_crossData,subst_coeffPower,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,X,m]
  have split := (coeff_power_congr q' F' R' S' (.eqRefl X') (eq_add_of_le (Common.le_of_lt_succ hi))).eqTrans
    (coeff_power_add _ _ _ _ _ _ _ hq hF hR)
  refine (mul_pair_congr _ _ _ _ split (convolution_pair_at _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (coeff_mul_interchange _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (tower_summand _ _ _ _ _ _ _).eqSymm
    (tower_summand _ _ _ _ _ _ _).eqSymm).eqTrans (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm

theorem tower_eval_jet_mul (q F R S X N A B a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (size : Γ ⊢[PRAAx] le (a+b) N)
    (ha : Γ ⊢[PRAAx] jetBound q F N A a) (hb : Γ ⊢[PRAAx] jetBound q F N B b) :
    Γ ⊢[PRAAx] towerEval q F R S X N (jetMul q F R S N A B) ≐
      coeffMul q F R S (towerEval q F R S X a A) (towerEval q F R S X b B) := by
  ipra_cases (zero_or_succ N) as [z,s] with [hq,hF,hR,size,ha,hb]
  · have za := le_antisymm (le_congr (.eqRefl _) z (le_trans (le_add_right a b) size)) (zero_le _)
    refine (tower_eval_congr _ _ _ _ (.eqRefl _) z (.eqRefl _)).eqTrans ((tower_eval_zero _ _ _ _ _ _).eqTrans ?_)
    refine Prf.eqSymm (Prf.eqTrans ?_ (empty_left_product q F R S (towerEval q F R S X b B)))
    exact mul_pair_congr _ _ _ _ ((tower_eval_congr _ _ _ _ (.eqRefl _) za (.eqRefl _)).eqTrans
      (tower_eval_zero _ _ _ _ _ _)) (.eqRefl _)
  · have hs := s
    ipra_rw [hs] at ha using [subst_jetBound]
    ipra_rw [hs] at hb using [subst_jetBound]
    ipra_rw [hs] using [subst_towerEval,subst_jetMul]
    refine bounded_triangle_product towerBody towerBody towerBody _ _ _ _ _ _ _ _ _ _
      (le_trans Common.one_le_two hq) hF (le_congr (.eqRefl _) hs size)
      (tower_fold_bound _ _ _ _ _ _ _ _ ha) (tower_fold_bound _ _ _ _ _ _ _ _ hb) ?_
    unfold rowsThrough
    ipra_enter [hi] with [hq,hF,hR] using [subst_crossData,subst_jetMul,pw]
    exact tower_diagonal _ _ _ _ _ _ _ _ _ hq hF hR hi

#print axioms tower_fold_bound
#print axioms tower_diagonal
#print axioms tower_eval_jet_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
