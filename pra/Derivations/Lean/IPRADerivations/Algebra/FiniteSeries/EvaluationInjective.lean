import IPRADerivations.Algebra.FiniteSeries.EvaluationLeading
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries
import IPRADerivations.Foundations.SequencePrefix

/-! # Evaluation at a series with invertible linear coefficient is injective

If `Z` has no constant term and its linear coefficient has an inverse
`w`, then `Δ(Z) = 0` forces every row of a normalized `Δ` to vanish.
By induction on `m`: when `Δ` vanishes below `m`, row `m` of `Δ(Z)` is
`δ_m · z₁^m` (`eval_jet_leading_power`), and `w^m` cancels `z₁^m`. The
length and the order are terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at same_through_induct)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Vanishing below `m` and at `m` gives vanishing below `succ m`. -/
theorem vanish_step (q F N A m : PTm n) (hv : Γ ⊢[PRAAx] jetVanish q F N A m)
    (hm : Γ ⊢[PRAAx] entry A m ≐ coeffZero q F) :
    Γ ⊢[PRAAx] jetVanish q F N A (succ m) := by
  unfold jetVanish
  ipra_enter [hi,hs] with [hv,hm] using [subst_jetVanish,subst_entry,subst_coeffZero]
  ipra_cases (lt_or_le (var 0) (Syn.shift m)) as [early,late] with [hv,hm,hi,hs]
  · exact jet_vanish_at _ _ _ _ _ _ hv hi early
  · have same := le_antisymm (Common.le_of_lt_succ hs) late
    exact (entry_congr (.eqRefl _) same).eqTrans hm

/-- Beyond the length nothing new has to vanish. -/
theorem vanish_step_late (q F N A m : PTm n) (hv : Γ ⊢[PRAAx] jetVanish q F N A m)
    (hNm : Γ ⊢[PRAAx] le N m) :
    Γ ⊢[PRAAx] jetVanish q F N A (succ m) := by
  unfold jetVanish
  ipra_enter [hi,_hs] with [hv,hNm] using [subst_jetVanish,subst_entry,subst_coeffZero]
  exact jet_vanish_at _ _ _ _ _ _ hv hi (lt_of_lt_of_le hi hNm)

/-- Cancel the power of an invertible coefficient from a normalized coefficient. -/
theorem cancel_power (q F R S z w δ m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hw : Γ ⊢[PRAAx] coeffMul q F R S z w ≐ coeffUnit q F R S)
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) δ ≐ δ)
    (h : Γ ⊢[PRAAx] coeffMul q F R S δ (coeffPower q F R S z m) ≐ coeffZero q F) :
    Γ ⊢[PRAAx] δ ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  let u := coeffUnit q F R S
  have lhs : Γ ⊢[PRAAx] coeffMul q F R S (coeffMul q F R S δ (coeffPower q F R S z m))
      (coeffPower q F R S w m) ≐ δ :=
    (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqTrans
      ((mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqSymm).eqTrans
        ((mul_pair_congr _ _ _ _ (.eqRefl _) ((coeff_power_congr _ _ _ _ hw (.eqRefl _)).eqTrans
          (coeff_unit_power _ _ _ _ _ hq hF hR))).eqTrans
          ((coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans fix)))
  exact lhs.eqSymm.eqTrans ((mul_pair_congr _ _ _ _ h (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))

/-- One row: if `Δ` vanishes below `m ≤ d` and `Δ(Z) = 0`, then row `m` of `Δ` is zero. -/
theorem entry_zero_of_vanish (q F R S d N Z Δ w m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z one) (hdN : Γ ⊢[PRAAx] lt d N)
    (hw : Γ ⊢[PRAAx] coeffMul q F R S (entry Z one) w ≐ coeffUnit q F R S)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) Δ ≐ Δ)
    (hz : Γ ⊢[PRAAx] evalJet q F R S d N Z Δ ≐ jetZero q F N)
    (hv : Γ ⊢[PRAAx] jetVanish q F (succ d) Δ m) (hmd : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] entry Δ m ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  have hmN := lt_of_le_of_lt hmd hdN
  have lead := eval_jet_leading_power q F R S d N Z Δ m pos low hv hmd hmN
  have zero_m := (entry_congr hz (.eqRefl _)).eqTrans (jet_zero_at _ _ _ _ hmN)
  have prod := lead.eqSymm.eqTrans zero_m
  have nfix := (jet_act_at q F R S (succ d) (coeffUnit q F R S) Δ m (Common.lt_succ_of_le hmd)).eqSymm.eqTrans
    (entry_congr fix (.eqRefl _))
  exact cancel_power _ _ _ _ _ _ _ _ hq hF hR hw nfix prod

/-- Agreement with zero through `i` is vanishing below `succ i`. -/
theorem vanish_of_same_through (q F N Δ i : PTm n)
    (h : Γ ⊢[PRAAx] sameThrough Δ (jetZero q F N) i) :
    Γ ⊢[PRAAx] jetVanish q F N Δ (succ i) := by
  unfold jetVanish
  ipra_enter [hj,hjs] with [h] using [subst_sameThrough,subst_jetZero,subst_entry,subst_coeffZero]
  exact (same_through_at h (Common.le_of_lt_succ hjs)).eqTrans (jet_zero_at _ _ _ _ hj)

/-- Evaluation at a series with invertible linear coefficient detects a normalized series:
`Δ(Z) = 0` forces `Δ` to agree with zero through `d`. -/
theorem eval_vanish (q F R S d N Z Δ w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z one) (hdN : Γ ⊢[PRAAx] lt d N)
    (hw : Γ ⊢[PRAAx] coeffMul q F R S (entry Z one) w ≐ coeffUnit q F R S)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) Δ ≐ Δ)
    (hz : Γ ⊢[PRAAx] evalJet q F R S d N Z Δ ≐ jetZero q F N) :
    Γ ⊢[PRAAx] sameThrough Δ (jetZero q F (succ d)) d := by
  have v0 : Γ ⊢[PRAAx] jetVanish q F (succ d) Δ zero := by
    unfold jetVanish
    ipra_enter [_hi,h0] using [subst_entry,subst_coeffZero]
    exact lt_zero_absurd _ h0
  refine same_through_induct _ _ _ ?_ ?_
  · exact (entry_zero_of_vanish q F R S d N Z Δ w zero hq hF hR low hdN hw fix hz v0 (zero_le d)).eqTrans
      (jet_zero_at _ _ _ _ (Common.lt_succ_of_le (zero_le d))).eqSymm
  · ipra_enter [hi,hs] with [hq,hF,hR,low,hdN,hw,fix,hz] using [subst_sameThrough,subst_jetZero,
      subst_entry,subst_jetVanish,subst_evalJet,subst_coeffMul,subst_coeffUnit,subst_jetAct,pw,
      ConciseIPRA.PTm.subst_succ]
    have hv := vanish_of_same_through _ _ _ _ _ hs
    have hsd : _ ⊢[PRAAx] le (succ (var 0)) (Syn.shift d) := hi
    exact (entry_zero_of_vanish _ _ _ _ _ _ _ _ _ _ hq hF hR low hdN hw fix hz hv hsd).eqTrans
      (jet_zero_at _ _ _ _ (Common.lt_succ_of_le hsd)).eqSymm

#print axioms vanish_step
#print axioms cancel_power
#print axioms entry_zero_of_vanish
#print axioms eval_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
