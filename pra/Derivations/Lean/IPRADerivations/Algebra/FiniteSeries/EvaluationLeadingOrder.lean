import IPRADerivations.Algebra.FiniteSeries.EvaluationLeading
import IPRADerivations.Algebra.FiniteSeries.EvaluationOrder
import IPRADerivations.Algebra.FiniteSeries.EvaluationInjective
import IPRADerivations.Algebra.FiniteSeries.LowestRow

/-! # Substitution of a series of higher order

Let `Z` vanish below `a ≥ 1`. If `A` vanishes below `m`, then `A(Z)`
vanishes below `a·m` and its row `a·m` is `A_m·z_a^m`: outer terms below
`m` vanish by hypothesis and powers above `m` vanish below `a·(m+1)`.
When `z_a` is the unit, row `a·m` reads off `A_m`, so `A(Z) = 0` below
`a·M` forces `A = 0` below `M`. This is the form of the lowest-term
argument for a polynomial in the `x`-coordinate of the formal point,
which has order two in the parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at same_through_induct)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Row `a·m` of `A(Z)` for `Z` vanishing below `a ≥ 1` and `A` vanishing below `m`. -/
theorem eval_jet_leading_order (q F R S d N Z A m a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha1 : Γ ⊢[PRAAx] le one a)
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a)
    (hA : Γ ⊢[PRAAx] jetVanish q F (succ d) A m)
    (hd : Γ ⊢[PRAAx] le m d) (hi : Γ ⊢[PRAAx] lt (a*m) N) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d N Z A) (a*m) ≐
      coeffMul q F R S (entry A m) (coeffPower q F R S (entry Z a) m) := by
  have apos : Γ ⊢[PRAAx] le one a := ha1
  refine (jet_sum_at _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (fold_single_slot _ _ _ _ _ m hq (Common.lt_succ_of_le hd) ?_).eqTrans ?_
  · ipra_enter [hj,ne] with [low,hA,hi,apos] using [subst_pairT,subst_taylorData,subst_jetVanish]
    ipra_scope j sh Δ shifting [m,a]
    refine (jet_slice_at _ _ _ _).eqTrans ?_
    refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
    ipra_cases (lt_or_le m' j) as [late,early] with [low,hA,hi,hj,ne,apos]
    · refine (mul_pair_congr _ _ _ _ (.eqRefl _) ?_).eqTrans (empty_product _ _ _ _ _)
      exact jet_vanish_at _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ low) hi
        (Order.mul_lt_mul_left apos late)
    ipra_cases (lt_or_eq_of_le early) as [small,eq] with [hA,hj,ne]
    · exact (mul_pair_congr _ _ _ _ ((jet_entry _ _).eqTrans (jet_vanish_at _ _ _ _ _ _ hA hj small))
        (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
    · exact .botE _ (ne.impE eq.eqSymm)
  · refine Prf.eqTrans ?_ (zero_add_product _ _ _ _ _ _ hq)
    refine sum_congr _ _ (.eqRefl _) ((jet_slice_at _ _ _ _).eqTrans ?_)
    refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (mul_pair_congr _ _ _ _ (jet_entry _ _) ?_)
    exact jet_power_leading _ _ _ _ _ _ _ _ hq low hi

/-- One row of the triangular argument for a substitution of order `a` with unit leading row. -/
theorem order_entry_zero (q F R S d N Z A m a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha1 : Γ ⊢[PRAAx] le one a)
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (lead : Γ ⊢[PRAAx] entry Z a ≐ coeffUnit q F R S)
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (entry A m) (coeffUnit q F R S) ≐ entry A m)
    (hA : Γ ⊢[PRAAx] jetVanish q F (succ d) A m) (hd : Γ ⊢[PRAAx] le m d)
    (hi : Γ ⊢[PRAAx] lt (a*m) N)
    (zero : Γ ⊢[PRAAx] entry (evalJet q F R S d N Z A) (a*m) ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry A m ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  have row := eval_jet_leading_order q F R S d N Z A m a pos ha1 low hA hd hi
  have unit_pow : Γ ⊢[PRAAx] coeffPower q F R S (entry Z a) m ≐ coeffUnit q F R S :=
    (coeff_power_congr _ _ _ _ lead (.eqRefl _)).eqTrans (coeff_unit_power _ _ _ _ _ hq hF hR)
  exact fix.eqSymm.eqTrans ((mul_pair_congr _ _ _ _ (.eqRefl _) unit_pow.eqSymm).eqTrans
    (row.eqSymm.eqTrans zero))

#print axioms eval_jet_leading_order
#print axioms order_entry_zero

/-- A row below `M` in the triangular argument, from vanishing below it. -/
theorem order_row_below (q F R S d N Z A M a m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha1 : Γ ⊢[PRAAx] le one a)
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (lead : Γ ⊢[PRAAx] entry Z a ≐ coeffUnit q F R S)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) A ≐ A)
    (hMN : Γ ⊢[PRAAx] le (a*M) N)
    (hz : Γ ⊢[PRAAx] jetVanish q F N (evalJet q F R S d N Z A) (a*M))
    (hv : Γ ⊢[PRAAx] jetVanish q F (succ d) A m) (hmM : Γ ⊢[PRAAx] lt m M) (hmd : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] entry A m ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  have hlt : Γ ⊢[PRAAx] lt (a*m) (a*M) := Order.mul_lt_mul_left ha1 hmM
  have hi : Γ ⊢[PRAAx] lt (a*m) N := lt_of_lt_of_le hlt hMN
  have fixm : Γ ⊢[PRAAx] coeffMul q F R S (entry A m) (coeffUnit q F R S) ≐ entry A m :=
    (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans
      ((jet_act_at _ _ _ _ _ _ _ _ (Common.lt_succ_of_le hmd)).eqSymm.eqTrans (entry_congr fix (.eqRefl m)))
  exact order_entry_zero q F R S d N Z A m a hq hF hR ha1 low lead fixm hv hmd hi
    (jet_vanish_at _ _ _ _ _ _ hz hi hlt)

/-- If `A(Z)` vanishes below `a·M` for `Z` of order `a` with unit leading row and `A` fixed by the
unit, then `A` vanishes below `M`. -/
theorem eval_order_vanish (q F R S d N Z A M a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha1 : Γ ⊢[PRAAx] le one a)
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (lead : Γ ⊢[PRAAx] entry Z a ≐ coeffUnit q F R S)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) A ≐ A)
    (hM1 : Γ ⊢[PRAAx] le one M) (hMd : Γ ⊢[PRAAx] le M (succ d)) (hMN : Γ ⊢[PRAAx] le (a*M) N)
    (hz : Γ ⊢[PRAAx] jetVanish q F N (evalJet q F R S d N Z A) (a*M)) :
    Γ ⊢[PRAAx] jetVanish q F (succ d) A M := by
  have hMs := Common.pos_of_one_le hM1
  have v0 : Γ ⊢[PRAAx] jetVanish q F (succ d) A zero := by
    unfold jetVanish
    ipra_enter [_hi,h0] using [subst_entry,subst_coeffZero]
    exact lt_zero_absurd _ h0
  have pM : Γ ⊢[PRAAx] le (pred M) d := Common.le_of_lt_succ (le_congr hMs (.eqRefl _) hMd)
  have through : Γ ⊢[PRAAx] sameThrough A (jetZero q F (succ d)) (pred M) := by
    refine same_through_induct _ _ _ ?_ ?_
    · have m0 : Γ ⊢[PRAAx] lt zero M := lt_congr (.eqRefl _) hMs.eqSymm (Common.lt_succ_of_le (zero_le _))
      exact (order_row_below q F R S d N Z A M a zero hq hF hR ha1 low lead fix hMN hz v0 m0
        (zero_le d)).eqTrans (jet_zero_at _ _ _ _ (Common.lt_succ_of_le (zero_le d))).eqSymm
    · ipra_enter [hi,hs] with [hq,hF,hR,ha1,low,lead,fix,hMN,hz,pM,hMs] using [subst_sameThrough,
        subst_jetZero,subst_entry,subst_jetVanish,subst_evalJet,subst_coeffUnit,subst_jetAct,pw,
        ConciseIPRA.PTm.subst_succ]
      ipra_scope i sh Δ shifting [q,F,R,S,d,N,Z,A,M,a]
      have hv := vanish_of_same_through _ _ _ _ _ hs
      have hmM : Δ ⊢[PRAAx] lt (succ i) M' := lt_congr (.eqRefl _) hMs.eqSymm (Common.succ_le_succ hi)
      have hmd : Δ ⊢[PRAAx] le (succ i) d' := le_trans hi pM
      exact (order_row_below q' F' R' S' d' N' Z' A' M' a' (succ i) hq hF hR ha1 low lead fix hMN hz hv
        hmM hmd).eqTrans (jet_zero_at _ _ _ _ (Common.lt_succ_of_le hmd)).eqSymm
  exact jet_vanish_mono _ _ _ _ _ _ (vanish_of_same_through _ _ _ _ _ through)
    (le_congr (.eqRefl _) hMs (le_refl _))

#print axioms order_row_below
#print axioms eval_order_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
