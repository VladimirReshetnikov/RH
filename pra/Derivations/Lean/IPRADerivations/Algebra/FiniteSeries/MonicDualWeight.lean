import IPRADerivations.Algebra.FiniteSeries.MonicCompanionStep
import IPRADerivations.Core.Rec2Tactic

/-! # Dual weights for the top coefficient of a monic quotient

The quotient of the monic polynomial by X^(i+1), discarding the
remainder, is dual to X^i for the pairing given by the top coefficient
of a product. Horner recursion computes these weights from the top down. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthResidueAdd (sum_vector_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def dualStart : PTm 1 :=
  let a := fstT (var 0)
  let b := sndT (var 0)
  coeffUnit (fstT a) (sndT a) (fstT b) (sndT b)

private def dualStep : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let q := fstT a
  let D := sndT a
  let R := fstT b
  let S := sndT b
  coeffAdd q D (coeffMul q D R S (var 1) (basis q D one))
    (coeffScale q D (coef q R (monus (pred D) (var 0))) (coeffUnit q D R S))

def dualWeight (q D R S i : PTm n) :=
  ap2 (rec2 dualStart dualStep) (monus (pred D) i) (pairT (pairT q D) (pairT R S))

omit [Coefficients] in
ipra_subst dualWeight [subst_ap2,subst_pairT,PTm.subst_pred,PTm.subst_monus]

theorem dual_weight_last (q D R S : PTm n) :
    Γ ⊢[PRAAx] dualWeight q D R S (pred D) ≐ coeffUnit q D R S := by
  unfold dualWeight
  ipra_rw [monus_self] using [subst_ap2]
  ipra_rec2 [subst_coeffUnit]

theorem dual_weight_step (q D R S i : PTm n) (hi : Γ ⊢[PRAAx] lt (succ i) D) :
    Γ ⊢[PRAAx] dualWeight q D R S i ≐
      coeffAdd q D (coeffMul q D R S (dualWeight q D R S (succ i)) (basis q D one))
        (coeffScale q D (coef q R (succ i)) (coeffUnit q D R S)) := by
  have j : Γ ⊢[PRAAx] lt i (pred D) := Common.le_pred_of_lt hi
  unfold dualWeight
  ipra_rw [Common.monus_succ_of_lt j] using [subst_ap2]
  ipra_rec2 [subst_coeffAdd,subst_coeffMul,subst_coeffScale,subst_coeffUnit,subst_basis,
    coef,rem,quo,pw,PTm.subst_pred,PTm.subst_monus]
  ipra_rw [Common.monus_monus_of_le (Common.le_pred_of_lt hi)]
    using [subst_coeffAdd,subst_coeffScale,coef,rem,quo,pw]

variable [MonicCoefficients] [CoordinateCoefficients]

private theorem dual_move (q D R S i V : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt (succ i) D)
    (ih : Γ ⊢[PRAAx] entry (coeffMul q D R S (dualWeight q D R S (succ i))
      (coeffMul q D R S (basis q D one) V)) (pred D) ≐
      rem (entry (coeffMul q D R S (basis q D one) V) (succ i)) q) :
    Γ ⊢[PRAAx] entry (coeffMul q D R S (dualWeight q D R S i) V) (pred D) ≐
      rem (entry V i) q := by
  have pos := le_trans Common.one_le_two hq
  have last := Common.pred_lt (Common.pos_of_one_le hD)
  let c := coef q R (succ i)
  have corr : Γ ⊢[PRAAx] coeffMul q D R S (coeffScale q D c (coeffUnit q D R S)) V ≐
      coeffScale q D c V := by
    refine (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_
    refine (scalar_right_congr q D c (monic_unit_action q D R S V hq hD hR)).eqTrans ?_
    refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
    ipra_rw [Common.mul_one_right] using [subst_coeffScale]
  dsimp only [c] at corr
  ipra_rw [dual_weight_step _ _ _ _ _ hi,add_mul_vec _ _ _ _ _ _ _ pos,
    coeff_mul_assoc _ _ _ _ _ _ _ hq hD hR,corr] using [subst_entry,subst_coeffMul,subst_coeffAdd]
  rw [coordinate_add,coordinate_scale]
  refine (sum_vector_at _ _ _ _ _ last).eqTrans ?_
  refine (congrAp2 remF (congrAdd ih (scalar_vector_at _ _ _ _ _ last)) (.eqRefl _)).eqTrans ?_
  exact (rem_add_rems _ _ (Common.pos_of_one_le pos)).eqSymm.eqTrans
    (companion_step q D R S V i hq hR hi)

/-- At step k test the weight on X^(N-k) Y. This puts the input required by
the previous step directly into the quantifier-free induction hypothesis. -/
private theorem dual_along_powers (q D R S Y N k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hN : Γ ⊢[PRAAx] le N (pred D))
    (hk : Γ ⊢[PRAAx] le k N) :
    let V := coeffMul q D R S (coeffPower q D R S (basis q D one) (monus N k)) Y
    Γ ⊢[PRAAx] entry (coeffMul q D R S (dualWeight q D R S (monus (pred D) k)) V) (pred D) ≐
      rem (entry V (monus (pred D) k)) q := by
  dsimp only
  ipra_induct_upto k using [subst_entry,subst_coeffMul,subst_dualWeight,subst_coeffPower,
    subst_basis,PTm.subst_pred,PTm.subst_monus,rem]
  · ipra_rw [monus_zero (pred D),dual_weight_last,monic_unit_action _ _ _ _ _ hq hD hR]
      using [subst_entry,subst_coeffMul,subst_dualWeight,rem]
    rw [coordinate_scale]
    exact (scalar_vector_at _ _ _ _ _ (Common.pred_lt (Common.pos_of_one_le hD))).eqTrans
      (congrAp2 remF (one_mul _) (.eqRefl _))
  · ipra_step [ih,hj] with [hq,hD,hR,hN,hk] using [subst_entry,subst_coeffMul,subst_dualWeight,
      subst_coeffPower,subst_basis,PTm.subst_pred,PTm.subst_monus,rem,pw]
    ipra_scope j sh Δ shifting [q,D,R,S,Y,N]
    have low := lt_of_lt_of_le hj hk
    have step := Common.monus_succ_of_lt (lt_of_lt_of_le low hN)
    have hi := lt_congr step (.eqRefl _) (lt_of_le_of_lt (Common.monus_le_self _ _)
      (Common.pred_lt (Common.pos_of_one_le hD)))
    have shift : Δ ⊢[PRAAx]
        coeffMul q' D' R' S' (coeffPower q' D' R' S' (basis q' D' one) (monus N' j)) Y' ≐
        coeffMul q' D' R' S' (basis q' D' one)
          (coeffMul q' D' R' S' (coeffPower q' D' R' S' (basis q' D' one) (monus N' (succ j))) Y') := by
      ipra_rw [Common.monus_succ_of_lt low,coeff_power_succ] using [subst_coeffMul,subst_coeffPower]
      exact (mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hD)
        (.eqRefl _)).eqTrans (coeff_mul_assoc _ _ _ _ _ _ _ hq hD hR)
    ipra_rw [step] at ih using [subst_entry,subst_coeffMul,subst_dualWeight,rem]
    refine dual_move _ _ _ _ _ _ hq hD hR hi ?_
    exact (entry_congr (mul_pair_congr _ _ _ _ (.eqRefl _) shift.eqSymm) (.eqRefl _)).eqTrans
      (ih.eqTrans (congrAp2 remF (entry_congr shift (.eqRefl _)) (.eqRefl _)))

/-- The top coefficient of the weighted product recovers the chosen coordinate
modulo q, including for inputs whose coordinates have not yet been reduced. -/
theorem top_dual (q D R S i Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] entry (coeffMul q D R S (dualWeight q D R S i) Y) (pred D) ≐
      rem (entry Y i) q := by
  let N := monus (pred D) i
  have pos := le_trans Common.one_le_two hq
  have idx : Γ ⊢[PRAAx] monus (pred D) N ≐ i := Common.monus_monus_of_le (Common.le_pred_of_lt hi)
  have h := dual_along_powers q D R S Y N N hq hD hR (Common.monus_le_self _ _) (le_refl _)
  dsimp only at h
  ipra_rw [idx,monus_self N,coeff_power_zero,monic_unit_action _ _ _ _ _ hq hD hR,
    coeff_scalar_right _ _ _ _ _ _ _ pos hD,one_product _ _ _ _ _ _ pos] at h
    using [subst_entry,subst_coeffMul,subst_dualWeight,subst_coeffPower,rem]
  refine h.eqTrans ?_
  rw [coordinate_scale]
  exact (congrAp2 remF (scalar_vector_at _ _ _ _ _ hi) (.eqRefl _)).eqTrans
    ((rem_rem' _ (Common.pos_of_one_le pos)).eqTrans (congrAp2 remF (one_mul _) (.eqRefl _)))

#print axioms dual_weight_last
#print axioms dual_weight_step
#print axioms top_dual

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
