import IPRADerivations.Algebra.DividedPowers.TableLinear
import IPRADerivations.Algebra.DividedPowers.TableZero

/-! # Distribute a divided-power product over a finite sum and drop terms it annihilates -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_mul_zero (q F R S N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] tableMul q F R S N A (jetZero q F N) ≐ jetZero q F N :=
  (table_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans (table_zero_mul _ _ _ _ _ _)

theorem table_zero_add_mul (q F R S N A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) (tableMul q F R S N A B) ≐ tableMul q F R S N A B := by
  apply sequence_congr_bounded jetAddBody (binomialProductBody jetEntry jetEntry)
  ipra_enter [hm] with [hq] using [subst_jetAddData,subst_jetZero,subst_tableMul,subst_productData]
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (binomial_product_at _ _ _ _ _ _ _ _ _).eqSymm)
  refine (sum_congr _ _ (jet_zero_at _ _ _ _ hm) (table_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  exact empty_add_fold _ _ _ _ _ hq

theorem table_sum_product (f g : PTm 2) (q F R S N A t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      tableMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift A)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] tableMul q F R S N A (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_tableMul,subst_jetSum]
  · refine (table_mul_congr _ _ _ _ _ (.eqRefl A) (jet_sum_zero f q F N x)).eqTrans ?_
    exact (table_mul_zero q F R S N A hq hF).eqTrans (jet_sum_zero g q F N y).eqSymm
  · ipra_step [ih,hi] with [hq,hF] using [subst_tableMul,subst_jetSum]
    refine (table_mul_congr _ _ _ _ _ (.eqRefl _) (jet_sum_succ f _ _ _ _ _)).eqTrans
      (Prf.eqTrans ?_ (jet_sum_succ g _ _ _ _ _).eqSymm)
    exact (table_mul_add _ _ _ _ _ _ _ _ hq hF).eqTrans
      (jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi))

/-- Discard any suffix whose terms are killed by left multiplication by A. -/
theorem table_mul_sum_cut (f : PTm 2) (q F R S N A y m t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hm : Γ ⊢[PRAAx] le m t)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ le (Syn.shift m) (var 0) ⟶
      tableMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift A)
        (inst2 f (var 0) (Syn.shift y)) ≐ jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))) :
    Γ ⊢[PRAAx] tableMul q F R S N A (jetSum f q F N t y) ≐
      tableMul q F R S N A (jetSum f q F N m y) := by
  refine Prf.impE (φ := le m t) ?_ hm
  ipra_induct_upto t using [subst_jetSum,subst_tableMul]
  · ipra_enter [hl]
    ipra_rw [le_antisymm hl (zero_le _)] using [subst_jetSum,subst_tableMul]
  · ipra_step [ih,hi] with [hq,hF] using [subst_jetSum,subst_tableMul]
    have tail := h.allOpen.wk2.impE hi
    ipra_enter [hl] with [hq,hF,ih,tail]
    ipra_cases (lt_or_eq_of_le hl) as [ltm,e] with [hq,hF,ih,tail]
    · have live := Common.le_of_lt_succ ltm
      refine (table_mul_congr _ _ _ _ _ (.eqRefl _) (jet_sum_succ _ _ _ _ _ _)).eqTrans ?_
      refine (table_mul_add _ _ _ _ _ _ _ _ hq hF).eqTrans ?_
      exact (jet_add_congr _ _ _ (ih.impE live) (tail.impE live)).eqTrans
        ((jet_add_comm _ _ _ _ _).eqTrans (table_zero_add_mul _ _ _ _ _ _ _ hq))
    · ipra_rw [e] using [subst_jetSum,subst_tableMul]

#print axioms table_mul_zero
#print axioms table_zero_add_mul
#print axioms table_sum_product
#print axioms table_mul_sum_cut

end LeanProofs.IPRA.Algebra.DividedPowers
