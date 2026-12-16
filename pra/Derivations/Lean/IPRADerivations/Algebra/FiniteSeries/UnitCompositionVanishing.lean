import IPRADerivations.Algebra.FiniteSeries.PrimeSquareVanishing

/-! # A series vanishes where its composition with a unit-linear series does

Let `A` be a normalized series and `G` a series without constant term whose
linear row is `c·1` for a scalar `c` invertible modulo the modulus. If the
composition `A(G)` vanishes below `M`, then `A` vanishes below `M`
(`vanish_of_unit_composition`).

By induction over the rows `m < M`: if `A` vanishes below `m ≥ 1`, row `m`
of `A(G)` is `A_m·(c·1)^m = c^m·A_m` (`eval_jet_leading_power`), and `c^m` is
invertible, so `A_m = 0`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at same_through_induct)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A normalized element killed by an invertible scalar power is zero. -/
theorem zero_of_unit_power_scale (q F R S c e m X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q)
    (fixX : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) X ≐ X)
    (inv : Γ ⊢[PRAAx] rem (e * c) q ≐ one)
    (h : Γ ⊢[PRAAx] coeffScale q F (pw c m) X ≐ coeffZero q F) :
    Γ ⊢[PRAAx] X ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  have hM := Common.pos_of_one_le pos
  have one_rem : Γ ⊢[PRAAx] rem one q ≐ one := (Division.div_mod_of_lt hM hq).andE₂
  have powers : Γ ⊢[PRAAx] rem (pw e m * pw c m) q ≐ rem one q :=
    (congrAp2 remF (pw_mul_bases e c m).eqSymm (.eqRefl q)).eqTrans
      ((Foundations.ChineseRemainder.rem_pow_congr hM (inv.eqTrans one_rem.eqSymm) m).eqTrans
        (congrAp2 remF (pw_base_one m) (.eqRefl q)))
  have red : Γ ⊢[PRAAx] coeffScale q F one X ≐ X := scale_one_of_fixed _ _ _ _ _ pos fixX
  have back : Γ ⊢[PRAAx] coeffScale q F (pw e m * pw c m) X ≐ coeffScale q F one X :=
    (coeff_scale_rem q F _ X pos).eqTrans ((scalar_left_congr q F X powers).eqTrans (coeff_scale_rem q F one X pos).eqSymm)
  exact red.eqSymm.eqTrans (back.eqSymm.eqTrans ((Coefficients.scale_mul q F (pw e m) (pw c m) X pos).eqSymm.eqTrans
    ((scalar_right_congr q F (pw e m) h).eqTrans (Coefficients.scalar_zero_vec q F (pw e m)))))

/-- If `A(G)` vanishes below `M` and `G` has linear row an invertible scalar, `A` vanishes
below `M`. -/
theorem vanish_of_unit_composition (q F R S d A G c e M : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) A ≐ A)
    (A0 : Γ ⊢[PRAAx] jetVanish q F (succ d) A one)
    (hG : Γ ⊢[PRAAx] jetVanish q F (succ d) G one)
    (G1 : Γ ⊢[PRAAx] entry G one ≐ coeffScalar q F R S c)
    (inv : Γ ⊢[PRAAx] rem (e * c) q ≐ one)
    (comp : Γ ⊢[PRAAx] jetVanish q F (succ d) (evalJet q F R S d (succ d) G A) M)
    (hM1 : Γ ⊢[PRAAx] le one M) (size : Γ ⊢[PRAAx] le M (succ d)) :
    Γ ⊢[PRAAx] jetVanish q F (succ d) A M := by
  have pos := le_trans Common.one_le_two hq
  have hMs : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le hM1
  have through : Γ ⊢[PRAAx] sameThrough A (jetZero q F (succ d)) (pred M) := by
    refine same_through_induct _ _ _ ?_ ?_
    · have z := jet_vanish_at _ _ _ _ _ _ A0 (Common.lt_succ_of_le (zero_le d)) (le_refl _)
      exact z.eqTrans (jet_zero_at _ _ _ _ (Common.lt_succ_of_le (zero_le d))).eqSymm
    · ipra_enter [hi,hs] with [hq,hF,hR,fix,hG,G1,inv,comp,size,hMs,pos] using
        [subst_sameThrough,subst_jetZero,subst_entry,subst_jetVanish,subst_jetAct,
        subst_coeffUnit,subst_coeffScalar,subst_evalJet,subst_coeffZero,pw,
        ConciseIPRA.PTm.subst_succ]
      ipra_scope i sh Δ shifting [q,F,R,S,d,A,G,c,e,M]
      have hv := vanish_of_same_through _ _ _ _ _ hs
      have hmM : Δ ⊢[PRAAx] lt (succ i) M' := le_congr (.eqRefl _) hMs.eqSymm (Common.succ_le_succ hi)
      have hmd : Δ ⊢[PRAAx] le (succ i) d' := Common.le_of_lt_succ (lt_of_lt_of_le hmM size)
      have hmN : Δ ⊢[PRAAx] lt (succ i) (succ d') := Common.lt_succ_of_le hmd
      let X := entry A' (succ i)
      let u := coeffUnit q' F' R' S'
      have fixm : Δ ⊢[PRAAx] coeffMul q' F' R' S' u X ≐ X :=
        (jet_act_at _ _ _ _ _ _ _ _ hmN).eqSymm.eqTrans (entry_congr fix (.eqRefl (succ i)))
      have fixr : Δ ⊢[PRAAx] coeffMul q' F' R' S' X u ≐ X := (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans fixm
      have lead := eval_jet_leading_power q' F' R' S' d' (succ d') G' A' (succ i) pos hG hv hmd hmN
      have lhs : Δ ⊢[PRAAx] coeffMul q' F' R' S' X (coeffPower q' F' R' S' (entry G' one) (succ i)) ≐
          coeffScale q' F' (pw c' (succ i)) X :=
        (mul_pair_congr _ _ _ _ (.eqRefl _) ((coeff_power_congr _ _ _ _ G1 (.eqRefl _)).eqTrans
          (coeff_scalar_power _ _ _ _ _ _ hq hF hR))).eqTrans
          ((coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans (scalar_right_congr _ _ _ fixr))
      have zero_row : Δ ⊢[PRAAx] coeffScale q' F' (pw c' (succ i)) X ≐ coeffZero q' F' :=
        lhs.eqSymm.eqTrans (lead.eqSymm.eqTrans (jet_vanish_at _ _ _ _ _ _ comp hmN hmM))
      exact (zero_of_unit_power_scale q' F' R' S' c' e' (succ i) X hq fixm inv zero_row).eqTrans
        (jet_zero_at _ _ _ _ hmN).eqSymm
  exact jet_vanish_mono _ _ _ _ _ _ (vanish_of_same_through _ _ _ _ _ through)
    (le_congr (.eqRefl _) hMs (le_refl _))

#print axioms zero_of_unit_power_scale
#print axioms vanish_of_unit_composition

end LeanProofs.IPRA.Algebra.FiniteSeries
