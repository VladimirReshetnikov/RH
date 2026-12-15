import IPRADerivations.Algebra.FiniteSeries.ScalarProductSum

/-! # Truncate a sum inside a product at one output degree

The discarded products need only vanish at the requested coefficient.
They can contribute to later degrees in the same stored series. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_mul_sum_prefix_at (g : PTm 2) (q F R S N A y t m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i N) (hm : Γ ⊢[PRAAx] le m t)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ le (Syn.shift m) (var 0) ⟶
      entry (jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift A) (inst2 g (var 0) (Syn.shift y))) (Syn.shift i) ≐
          coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A (jetSum g q F N t y)) i ≐
      entry (jetMul q F R S N A (jetSum g q F N m y)) i := by
  ipra_rw [jet_mul_sum _ _ _ _ _ _ _ _ t hq,jet_mul_sum _ _ _ _ _ _ _ _ m hq] using [subst_entry]
  refine (jet_sum_at _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_sum_at _ _ _ _ _ _ _ hi).eqSymm)
  refine fold_extend _ _ _ _ _ _ hq hm ?_
  ipra_enter [hj,lo] using [subst_leftData]
  refine (jet_slice_at _ _ _ _).eqTrans ((entry_congr (left_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_)
  exact (h.allOpen.wk2.impE hj).impE lo

theorem jet_mul_monomial_before (q F R S N A e B i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i N) (he : Γ ⊢[PRAAx] lt i e) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A (jetMonomial q F N e B)) i ≐ coeffZero q F :=
  (entry_congr (jet_mul_comm _ _ _ _ _ _ _ hq hF) (.eqRefl _)).eqTrans
    (jet_monomial_mul_before _ _ _ _ _ _ _ _ _ hi he)

#print axioms jet_mul_sum_prefix_at
#print axioms jet_mul_monomial_before

end LeanProofs.IPRA.Algebra.FiniteSeries
