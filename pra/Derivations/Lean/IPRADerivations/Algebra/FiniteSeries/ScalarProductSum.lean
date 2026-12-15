import IPRADerivations.Algebra.FiniteSeries.Rectangle
import IPRADerivations.Algebra.FiniteSeries.MonomialShift

/-! # One coefficient of a product with a sum of series -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each summand of the product contributes a natural multiple of V
at degree i. Only that degree is needed, and the other entries may be
arbitrary. -/
theorem jet_mul_sum_scalar_at (g f : PTm 2) (q F R S N A m x y i V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i N)
    (hz : Γ ⊢[PRAAx] coeffScale q F zero V ≐ coeffZero q F)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift A) (inst2 g (var 0) (Syn.shift x))) (Syn.shift i) ≐
        coeffScale (Syn.shift q) (Syn.shift F) (inst2 f (var 0) (Syn.shift y)) (Syn.shift V))) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A (jetSum g q F N m x)) i ≐
      coeffScale q F (ap2 (sumF f) m y) V := by
  refine (entry_congr (jet_mul_sum _ _ _ _ _ _ _ _ _ hq) (.eqRefl _)).eqTrans ?_
  ipra_induct_upto m using [subst_entry,subst_jetSum,subst_leftData,subst_coeffScale,subst_ap2]
  · ipra_rw [sum_zero,jet_sum_zero] using [subst_coeffScale,subst_entry]
    exact (jet_zero_at _ _ _ _ hi).eqTrans hz.eqSymm
  · ipra_step [ih,hj] with [hq,hi] using
      [subst_entry,subst_jetSum,subst_leftData,subst_coeffScale,subst_ap2]
    refine (entry_congr (jet_sum_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      ((jet_add_at _ _ _ _ _ _ hi).eqTrans ?_)
    ipra_rw [sum_succ'] using [subst_coeffScale]
    refine .eqTrans ?_ (scalar_add_vec _ _ _ _ _ hq).eqSymm
    exact sum_congr _ _ ih ((entry_congr (left_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (rows.allOpen.wk2.impE hj))

theorem jet_mul_monomial_at (q F R S N A e B i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i N) (he : Γ ⊢[PRAAx] le e i) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A (jetMonomial q F N e B)) i ≐
      coeffMul q F R S B (entry A (monus i e)) :=
  (entry_congr (jet_mul_comm _ _ _ _ _ _ _ hq hF) (.eqRefl _)).eqTrans
    (jet_monomial_mul_at _ _ _ _ _ _ _ _ _ hq hi he)

#print axioms jet_mul_sum_scalar_at
#print axioms jet_mul_monomial_at

end LeanProofs.IPRA.Algebra.FiniteSeries
