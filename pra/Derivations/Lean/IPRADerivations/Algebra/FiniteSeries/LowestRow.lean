import IPRADerivations.Algebra.FiniteSeries.EvaluationConstant
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinearTerm
import IPRADerivations.Algebra.FiniteSeries.EvaluationOrder
import IPRADerivations.Algebra.FiniteSeries.CutBelow

/-! # The lowest row of two compositions

Let `f` vanish below `m ≥ 1` and let `g` have no constant term. In row
`m`, the composition `f(g(T))` only sees `f_m·g₁^m`
(`eval_jet_leading_power`), and `g(f(T))` only sees the linear term of
`g`: the constant term of `g` lives in row zero, and its terms of
order at least two vanish below `2m`. So if `f` and `g` commute, then
`f_m·g₁^m = g₁·f_m`. This is the lowest-term step for the
multiplication-by-`p` series. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Adding zero to a product. -/
theorem product_add_zero (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S A B) (coeffZero q F) ≐ coeffMul q F R S A B :=
  (add_comm_vec _ _ _ _).eqTrans (zero_add_product _ _ _ _ _ _ hq)

/-- Vanishing below a larger order implies vanishing below a smaller one. -/
theorem jet_vanish_mono (q F N Z a b : PTm n) (h : Γ ⊢[PRAAx] jetVanish q F N Z b)
    (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] jetVanish q F N Z a := by
  unfold jetVanish
  ipra_enter [hi,ha] with [h,hab] using [subst_jetVanish,subst_entry,subst_coeffZero]
  exact jet_vanish_at _ _ _ _ _ _ h hi (lt_of_lt_of_le ha hab)

/-- Row `m ≥ 1` of `C(Z)` when `Z` vanishes below `m`: only the linear term of `C` reaches it. -/
theorem eval_low_order_row (q F R S d Z C m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) (lowZ : Γ ⊢[PRAAx] jetVanish q F (succ d) Z m)
    (hm : Γ ⊢[PRAAx] le one m) (hmN : Γ ⊢[PRAAx] lt m (succ d)) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d (succ d) Z C) m ≐
      coeffMul q F R S (coeffMul q F R S (entry C one) (coeffUnit q F R S)) (entry Z m) := by
  let N := succ d
  let M := jetMonomial q F N
  have pos := le_trans Common.one_le_two hq
  have low1 := jet_vanish_mono _ _ _ _ _ _ lowZ hm
  have split : Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) C ≐
      jetAdd q F N (jetAdd q F N (M one (entry C one)) (cutBelow q F N C two)) (M zero (entry C zero)) := by
    refine jet_two_terms _ _ _ _ _ _ _ _ _ pos (le_refl _) (le_refl _) (.impI (.eqRefl _)) (.impI (.eqRefl _)) ?_
    ipra_enter [_hi,early,hz,ho]
    ipra_cases (zero_or_succ (var 0)) as [z,s] with [hz,ho,early]
    · exact .botE _ (hz.impE z.eqSymm)
    · exact .botE _ (ho.impE (le_antisymm (Common.one_le_of_pos s) (Common.le_of_lt_succ early)))
  have whole : Γ ⊢[PRAAx] evalJet q F R S d N Z C ≐
      jetAdd q F N (jetAdd q F N (evalJet q F R S d N Z (M one (entry C one)))
        (evalJet q F R S d N Z (cutBelow q F N C two))) (evalJet q F R S d N Z (M zero (entry C zero))) :=
    (eval_jet_prepend_zero _ _ _ _ _ _ _ _ pos).eqSymm.eqTrans
      ((eval_jet_congr _ _ _ _ _ _ (.eqRefl _) split).eqTrans
        ((eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqTrans
          (jet_add_congr _ _ _ (eval_jet_add _ _ _ _ _ _ _ _ _ pos) (.eqRefl _))))
  have linear := (entry_congr (eval_jet_linear_term_unit q F R S d N Z (entry C one) hq hF hR hd)
    (.eqRefl m)).eqTrans (jet_act_at _ _ _ _ _ _ _ _ hmN)
  have e2 : Γ ⊢[PRAAx] m + m ≐ m * two := by ipra_ring
  have hm2 : Γ ⊢[PRAAx] lt m (m * two) :=
    le_congr (succ_eq_add_one m).eqSymm e2 (add_le_add₂ (le_refl m) hm)
  have cutRow := jet_vanish_at _ _ _ _ _ _
    (eval_jet_vanish q F R S d N Z (cutBelow q F N C two) m two lowZ (cut_below_vanish q F N C two)
      (Common.succ_le_succ hd)) hmN hm2
  have mon := (jet_power_zero q F R S N Z (Γ := Γ)).eqTrans (jet_monomial_const _ _ _ _).eqSymm
  have constJet := (eval_jet_monomial q F R S d N Z zero (entry C zero) one hq hF hR low1
      (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _))).eqTrans
    ((jet_act_congr _ _ _ _ _ (.eqRefl _) mon).eqTrans (jet_act_monomial _ _ _ _ _ _ _ _ pos))
  have ne : Γ ⊢[PRAAx] neg (zero ≐ m) :=
    .impI (lt_zero_absurd _ (le_congr (.eqRefl _) Prf.hyp0.eqSymm hm.wk))
  have constRow := (entry_congr constJet (.eqRefl m)).eqTrans (jet_monomial_miss _ _ _ _ _ _ hmN ne)
  refine (entry_congr whole (.eqRefl m)).eqTrans ?_
  refine (jet_add_at _ _ _ _ _ _ hmN).eqTrans ?_
  refine (sum_congr _ _ ((jet_add_at _ _ _ _ _ _ hmN).eqTrans (sum_congr _ _ linear cutRow)) constRow).eqTrans ?_
  exact (sum_congr _ _ (product_add_zero _ _ _ _ _ _ pos) (.eqRefl _)).eqTrans (product_add_zero _ _ _ _ _ _ pos)

/-- The lowest row of two commuting compositions. If `f` vanishes below `m ≥ 1`, `g` has no
constant term and `f(g) = g(f)` in row `m`, then `f_m·g₁^m = (g₁·1)·f_m`. -/
theorem commuting_lowest_row (q F R S d f g m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (hf : Γ ⊢[PRAAx] jetVanish q F (succ d) f m) (hg : Γ ⊢[PRAAx] jetVanish q F (succ d) g one)
    (hm : Γ ⊢[PRAAx] le one m) (hmd : Γ ⊢[PRAAx] le m d)
    (comm : Γ ⊢[PRAAx] entry (evalJet q F R S d (succ d) g f) m ≐
      entry (evalJet q F R S d (succ d) f g) m) :
    Γ ⊢[PRAAx] coeffMul q F R S (entry f m) (coeffPower q F R S (entry g one) m) ≐
      coeffMul q F R S (coeffMul q F R S (entry g one) (coeffUnit q F R S)) (entry f m) := by
  have pos := le_trans Common.one_le_two hq
  have hmN : Γ ⊢[PRAAx] lt m (succ d) := Common.lt_succ_of_le hmd
  exact (eval_jet_leading_power q F R S d (succ d) g f m pos hg hf hmd hmN).eqSymm.eqTrans
    (comm.eqTrans (eval_low_order_row q F R S d f g m hq hF hR hd hf hm hmN))

#print axioms eval_low_order_row
#print axioms commuting_lowest_row

end LeanProofs.IPRA.Algebra.FiniteSeries
