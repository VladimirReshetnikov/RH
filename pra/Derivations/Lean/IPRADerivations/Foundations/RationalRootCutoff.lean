import IPRADerivations.Core.Search
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.Pairing
import IPRADerivations.Core.LinearCombination

/-! Round the positive rational power of the final level's target
to an integer without an unbounded real search. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelRationalCutoff

open_ipra
open LeanProofs.IPRA.Search (mu search_found search_minimal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def test : PTm 2 :=
  let z := var 1
  monus (fstT z) (fstT (sndT z)*pw (succ (var 0)) (sndT (sndT z)))

private def pack (U V E : PTm n) : PTm n := pairT U (pairT V E)

private theorem test_at (i U V E : PTm n) :
    Γ ⊢[PRAAx] inst2 test i (pack U V E) ≐ monus U (V*pw (succ i) E) := by
  simp only [test, pack, inst2, PTm.subst_monus, PTm.subst_mul, PTm.subst_succ, pw, subst_ap2,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have ps := snd_pair (Γ := Γ) U (pairT V E)
  exact congrMonus (fst_pair U _) (congrMul ((congrFst ps).eqTrans (fst_pair V E))
    (congrAp2 powF ((congrSnd ps).eqTrans (snd_pair V E)) (.eqRefl _)))

private def offset (U V E : PTm n) : PTm n := mu test (succ U) (pack U V E)

/-- The first positive integer at or above the E-th root of U/V. -/
def roundUp (U V E : PTm n) : PTm n := succ (offset U V E)

theorem round_up_lower (U V E : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le U (V*pw (roundUp U V E) E) := by
  have bound := le_trans (le_succ_self (Γ := Γ) U) (le_base_pw hE (a := succ U))
  have live : Γ ⊢[PRAAx] le U (V*pw (succ U) E) :=
    le_trans bound (le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right _ hV))
  have accept := (test_at U U V E).eqTrans live
  have found := search_found accept (le_refl (succ U))
  exact (test_at (offset U V E) U V E).eqSymm.eqTrans found.andE₂.andE₁

/-- Rounding the positive root costs at most a factor two in the
integer scale, expressed in exact cleared powers. -/
theorem round_up_factor_two (U V E : PTm n)
    (hV : Γ ⊢[PRAAx] le V U) :
    Γ ⊢[PRAAx] le (V*pw (roundUp U V E) E) (pw two E*U) := by
  let j := offset U V E
  refine .orE (zero_or_succ j) ?_ ?_
  · let Δ := (j ≐ zero)::Γ
    have eq : Δ ⊢[PRAAx] V*pw (roundUp U V E) E ≐ V :=
      (congrMul (.eqRefl V) ((congrAp2 powF (.eqRefl E) (congrSucc Prf.hyp0)).eqTrans (pw_base_one E))).eqTrans
        (Common.mul_one_right V)
    exact le_congr eq.eqSymm (.eqRefl _) (le_trans hV.wk
      (le_congr (one_mul U) (.eqRefl _) (mul_le_mul_right U (pw_one_le Common.one_le_two E))))
  · let Δ := (j ≐ succ (pred j))::Γ
    have hj : Δ ⊢[PRAAx] j ≐ succ (pred j) := Prf.hyp0
    have earlier := search_minimal (f := test) (N := succ U) (x := pack U V E) (Common.pred_lt hj)
    have below : Δ ⊢[PRAAx] lt (V*pw j E) U := by
      refine .orE (lt_or_le (V*pw j E) U) Prf.hyp0 ?_
      have ge : (le U (V*pw j E)::Δ) ⊢[PRAAx] le U (V*pw j E) := Prf.hyp0
      have read := (test_at (Γ := le U (V*pw j E)::Δ) (pred j) U V E).eqTrans
        (congrMonus (.eqRefl _) (congrMul (.eqRefl _) (congrAp2 powF (.eqRefl _) hj.wk.eqSymm)))
      exact .botE _ (.impE earlier.wk (read.eqTrans ge))
    have twice : Δ ⊢[PRAAx] le (roundUp U V E) (two*j) :=
      le_congr (succ_eq_add_one j).eqSymm (by ipra_ring)
        (add_le_add_left j (Common.one_le_of_pos hj))
    have expanded : Δ ⊢[PRAAx] V*pw (two*j) E ≐ pw two E*(V*pw j E) :=
      (congrMul (.eqRefl V) (pw_mul_bases two j E)).eqTrans (by ipra_ring)
    exact le_trans (le_congr (.eqRefl _) expanded (mul_le_mul_left V (pw_le_pw E twice)))
      (mul_le_mul_left (pw two E) (le_of_lt below))

/-- The greatest integer whose E-th power is at most U/V. Searching
at succ U includes the exact boundary when U/V is a perfect power. -/
def roundDown (U V E : PTm n) := offset (succ U) V E

ipra_subst roundDown [offset,mu,pack]

theorem round_down_bounds (U V E : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hE : Γ ⊢[PRAAx] le one E) :
    let j := roundDown U V E
    Γ ⊢[PRAAx] le (V*pw j E) U ⋏ lt U (V*pw (succ j) E) := by
  intro j
  refine .andI ?_ (round_up_lower (succ U) V E hV hE)
  refine .orE (zero_or_succ j) ?_ ?_
  · have hz : (j ≐ zero)::Γ ⊢[PRAAx] j ≐ zero := .hyp0
    have p := (congrAp2 powF (Common.pos_of_one_le hE.wk) hz).eqTrans
      ((pw_succ _ _).eqTrans (mul_zero _))
    exact le_congr ((congrMul (.eqRefl V) p).eqTrans (mul_zero _)).eqSymm (.eqRefl _) (zero_le _)
  let Δ := (j ≐ succ (pred j))::Γ
  have hj : Δ ⊢[PRAAx] j ≐ succ (pred j) := .hyp0
  have earlier := search_minimal (f := test) (N := succ (succ U)) (x := pack (succ U) V E)
    (Common.pred_lt hj)
  refine .orE (lt_or_le U (V*pw j E)) ?_ .hyp0
  have read := (test_at (Γ := lt U (V*pw j E)::Δ) (pred j) (succ U) V E).eqTrans
    (congrMonus (.eqRefl _) (congrMul (.eqRefl _) (congrAp2 powF (.eqRefl _) hj.wk.eqSymm)))
  exact .botE _ (.impE earlier.wk (read.eqTrans Prf.hyp0))

#print axioms round_down_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelRationalCutoff
