import IPRADerivations.Algebra.FiniteSeries.JetEuler
import IPRADerivations.Algebra.FiniteSeries.EulerProduct

/-! # The Euler product rule for univariate jets

Every summand of degree m is a product in degrees i and m−i.
Use the scalar identity m = i + (m−i) inside the coefficient sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem jet_euler_pair (q F R S N A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] lt m N) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let E := jetEuler q F N
    Γ ⊢[PRAAx] coeffScale q F m (convolutionPair q F R S A B m i) ≐
      coeffAdd q F (convolutionPair q F R S (E A) B m i) (convolutionPair q F R S A (E B) m i) := by
  dsimp only
  have l := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have r := lt_of_le_of_lt (Common.monus_le_self m i) hm
  unfold convolutionPair
  refine Prf.eqTrans ?_ (sum_congr _ _
    ((mul_pair_congr _ _ _ _ (jet_euler_at _ _ _ _ _ l) (.eqRefl _)).eqTrans
      (coeff_scalar_left _ _ _ _ _ _ _ hq))
    ((mul_pair_congr _ _ _ _ (.eqRefl _) (jet_euler_at _ _ _ _ _ r)).eqTrans
      (coeff_scalar_right _ _ _ _ _ _ _ hq hF))).eqSymm
  refine Prf.eqTrans ?_ (scalar_add_vec _ _ _ _ _ hq)
  exact (show Γ ⊢[PRAAx] coeffScale q F m (convolutionPair q F R S A B m i) ≐
      coeffScale q F (i + monus m i) (convolutionPair q F R S A B m i) by
    ipra_congr (coeffScale (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q,.eqRefl F,eq_add_of_le (Common.le_of_lt_succ hi),.eqRefl _])

theorem jet_euler_mul (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    let E := jetEuler q F N
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] E (mul A B) ≐ jetAdd q F N (mul (E A) B) (mul A (E B)) := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] with [hq,hF] using [subst_jetEuler,subst_jetMul,subst_jetAdd]
  refine (jet_euler_at _ _ _ _ _ hm).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  refine Prf.eqTrans ?_ ((jet_add_at _ _ _ _ _ _ hm).eqTrans
    (sum_congr _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm) (jet_mul_at _ _ _ _ _ _ _ _ hm))).eqSymm
  refine fold_scale_add _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq,hF,hm] using [subst_jetEuler,subst_crossData]
  refine (scalar_right_congr _ _ _ (convolution_pair_at _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (sum_congr _ _ (convolution_pair_at _ _ _ _ _ _ _ _)
    (convolution_pair_at _ _ _ _ _ _ _ _)).eqSymm
  exact jet_euler_pair _ _ _ _ _ _ _ _ _ hq hF hm hi

#print axioms jet_euler_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
