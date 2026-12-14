import IPRADerivations.Algebra.FiniteSeries.TowerConvolution

/-! # Zero padding for a full product of two coefficient tables -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def cutAboveBody : PTm 2 :=
  let z := fstT (var 1)
  let a := fstT (sndT (var 1))
  let E := sndT (sndT (var 1))
  select (eqb (monus a (var 0)) zero) (entry E (var 0)) z

/-- Copy the first a entries and fill the rest of the length-N table with zero. -/
def cutAbove (q F N E a : PTm n) :=
  sequence cutAboveBody N (pairT (coeffZero q F) (pairT a E))
omit [Coefficients] in
ipra_subst cutAbove [subst_sequence,subst_coeffZero]

theorem cut_above_at (q F N E a i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (cutAbove q F N E a) i ≐
      select (eqb (monus a i) zero) (entry E i) (coeffZero q F) := by
  refine (sequence_decode cutAboveBody hi).eqTrans ?_
  ipra_eval [cutAboveBody,subst_select,subst_eqb,subst_entry,subst_coeffZero]

theorem cut_above_keep (q F N E a i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (ha : Γ ⊢[PRAAx] lt i a) :
    Γ ⊢[PRAAx] entry (cutAbove q F N E a) i ≐ entry E i :=
  (cut_above_at _ _ _ _ _ _ hi).eqTrans
    (select_zero _ _ _ (eqb_zero_of_gt (Common.one_le_monus_of_lt _ _ ha)))

theorem cut_above_bound (q F N E a : PTm n) :
    Γ ⊢[PRAAx] jetBound q F N (cutAbove q F N E a) a := by
  unfold jetBound
  ipra_enter [hi,ha] using [subst_cutAbove]
  exact (cut_above_at _ _ _ _ _ _ hi).eqTrans (select_one _ _ _ (eqb_of_eq ha))

theorem tower_eval_cut_above (q F R S X N A a : PTm n) (ha : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] towerEval q F R S X a (cutAbove q F N A a) ≐ towerEval q F R S X a A := by
  unfold towerEval towerTail
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [ha] using [subst_crossData,subst_cutAbove]
  refine (tower_summand _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (tower_summand _ _ _ _ _ _ _).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (cut_above_keep _ _ _ _ _ _ (lt_of_lt_of_le hi ha) hi)

def towerConvolution (q F R S D A B : PTm n) :=
  jetMul q F R S (D+D) (cutAbove q F (D+D) A D) (cutAbove q F (D+D) B D)
omit [Coefficients] in
ipra_subst towerConvolution [subst_jetMul,subst_cutAbove]

theorem tower_convolution_at (q F R S D A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i (D+D)) :
    Γ ⊢[PRAAx] entry (towerConvolution q F R S D A B) i ≐
      cauchy jetEntry jetEntry q F R S (cutAbove q F (D+D) A D) (cutAbove q F (D+D) B D) i :=
  jet_mul_at _ _ _ _ _ _ _ _ hi

theorem tower_eval_convolution (q F R S X D A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] towerEval q F R S X (D+D) (towerConvolution q F R S D A B) ≐
      coeffMul q F R S (towerEval q F R S X D A) (towerEval q F R S X D B) := by
  refine (tower_eval_jet_mul _ _ _ _ _ _ _ _ _ _ hq hF hR (le_refl _)
    (cut_above_bound _ _ _ _ _) (cut_above_bound _ _ _ _ _)).eqTrans ?_
  exact mul_pair_congr _ _ _ _ (tower_eval_cut_above _ _ _ _ _ _ _ _ (le_add_right _ _))
    (tower_eval_cut_above _ _ _ _ _ _ _ _ (le_add_right _ _))

#print axioms cut_above_at
#print axioms cut_above_keep
#print axioms cut_above_bound
#print axioms tower_eval_cut_above
#print axioms tower_convolution_at
#print axioms tower_eval_convolution

end LeanProofs.IPRA.Algebra.FiniteSeries
