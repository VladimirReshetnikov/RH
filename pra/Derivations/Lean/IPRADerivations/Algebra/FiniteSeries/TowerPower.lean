import IPRADerivations.Algebra.FiniteSeries.TowerConvolution
import IPRADerivations.Algebra.FiniteSeries.TowerLinear
import IPRADerivations.Algebra.FiniteSeries.TopVanishing

/-! # Evaluating products of polynomial jets at full support

`towerEval … X N A` is `Σ_{j<N} X^j A_j` in a coefficient packet. When the
entries of `A` vanish from index `b` on, the terms from `b` to `N` contribute
nothing (`tower_tail_bound`), so the evaluation can be cut to the support
(`tower_eval_bound`). With the sharp degree bound of a product
(`ProductTop.jet_mul_vanish_above`, read as a `jetBound` by
`bound_of_vanish_above`), evaluation turns one more factor of a power into one
more product in the packet (`tower_eval_power_step`). This is the step of the
substitution of a monic polynomial into a monic presentation, where
`f₀(Y)^D` must be read with its exact degree `f·D`. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Vanishing above `d` is the bound `d + 1`. -/
theorem bound_of_vanish_above (q F N A d : PTm n) (h : Γ ⊢[PRAAx] jetVanishAbove q F N A d) :
    Γ ⊢[PRAAx] jetBound q F N A (succ d) := by
  unfold jetBound
  ipra_enter [hi,hb] with [h] using [subst_jetVanishAbove]
  exact jet_vanish_above_at _ _ _ _ _ _ h hi hb

theorem tower_tail_step (q F R S X N A b j : PTm n) (hA : Γ ⊢[PRAAx] jetBound q F N A b)
    (hj : Γ ⊢[PRAAx] lt (b+j) N) (ih : Γ ⊢[PRAAx] towerTail q F R S X b j A ≐ coeffZero q F) :
    Γ ⊢[PRAAx] towerTail q F R S X b (succ j) A ≐ coeffZero q F :=
  (tower_tail_succ _ _ _ _ _ _ _ _).eqTrans ((sum_congr _ _ ih ((mul_pair_congr _ _ _ _ (.eqRefl _)
    (jet_bound_at _ _ _ _ _ _ hA hj (le_add_right b j))).eqTrans (empty_product _ _ _ _ _))).eqTrans
    (empty_add_empty _ _))

theorem lt_add_left_of_lt {b j m : PTm n} (h : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] lt (b + j) (b + m) :=
  lt_congr (add_comm j b) (add_comm m b) (add_lt_add_of_lt h)

/-- The terms past the support of a jet contribute nothing. -/
theorem tower_tail_bound (q F R S X N A b m : PTm n) (hA : Γ ⊢[PRAAx] jetBound q F N A b)
    (hm : Γ ⊢[PRAAx] le (b+m) N) : Γ ⊢[PRAAx] towerTail q F R S X b m A ≐ coeffZero q F := by
  ipra_induct_upto m using [subst_towerTail,subst_coeffZero]
  · exact tower_tail_zero _ _ _ _ _ _ _
  · ipra_step [ih,less] with [hA,hm] using [subst_towerTail,subst_coeffZero,subst_jetBound]
    exact tower_tail_step _ _ _ _ _ _ _ _ (var 0) hA (lt_of_lt_of_le (lt_add_left_of_lt less) hm) ih

/-- Evaluation at full length equals evaluation over the support. -/
theorem tower_eval_bound (q F R S X N A b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetBound q F N A b) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] towerEval q F R S X N A ≐ towerEval q F R S X b A := by
  have split := eq_add_of_le hb
  refine (tower_eval_congr q F R S (.eqRefl X) split (.eqRefl A)).eqTrans
    ((tower_eval_split _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_)
  have tail := tower_tail_bound q F R S X N A b (monus N b) hA (le_congr (.eqRefl _) split.eqSymm (le_refl _))
  refine (sum_congr _ _ (.eqRefl _) ((mul_pair_congr _ _ _ _ (.eqRefl _) tail).eqTrans
    (empty_product _ _ _ _ _))).eqTrans ?_
  have unit := tower_eval_unit q F R S X b A hq hF hR
  exact (add_comm_vec _ _ _ _).eqTrans ((sum_congr _ _ (.eqRefl _) unit.eqSymm).eqTrans
    ((zero_add_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans unit))

/-- One more factor: with `A^D` vanishing above `e`, `A` above `a`,
and `e + a + 1 < N` the evaluation of `A^(D+1)` is the product of the evaluations. -/
theorem tower_eval_power_step (q F R S X N A D e a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hP : Γ ⊢[PRAAx] jetVanishAbove q F N (jetPower q F R S N A D) e)
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a) (size : Γ ⊢[PRAAx] lt (succ (e + a)) N) :
    (Γ ⊢[PRAAx] jetVanishAbove q F N (jetPower q F R S N A (succ D)) (e + a)) ∧
    (Γ ⊢[PRAAx] towerEval q F R S X N (jetPower q F R S N A (succ D)) ≐
      coeffMul q F R S (towerEval q F R S X N (jetPower q F R S N A D)) (towerEval q F R S X N A)) := by
  have pos := le_trans Common.one_le_two hq
  have ps := jet_power_succ (Γ := Γ) q F R S N A D
  have vanish : Γ ⊢[PRAAx] jetVanishAbove q F N (jetPower q F R S N A (succ D)) (e + a) := by
    ipra_rw [ps] using [subst_jetVanishAbove]
    exact jet_mul_vanish_above _ _ _ _ _ _ _ _ _ pos hP hA
  refine ⟨vanish, ?_⟩
  have bP := bound_of_vanish_above _ _ _ _ _ hP
  have bA := bound_of_vanish_above _ _ _ _ _ hA
  have h1 : Γ ⊢[PRAAx] le (succ (e + a)) N := le_of_lt size
  have le_eN : Γ ⊢[PRAAx] le (succ e) N := le_trans (Common.lt_succ_of_le (le_add_right e a)) h1
  have le_aN : Γ ⊢[PRAAx] le (succ a) N := le_trans (Common.lt_succ_of_le (le_add_left a e)) h1
  have total : Γ ⊢[PRAAx] le (succ e + succ a) N := le_congr (by ipra_ring) (.eqRefl _) size
  refine (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) ps).eqTrans ?_
  refine (tower_eval_jet_mul _ _ _ _ _ _ _ _ _ _ hq hF hR total bP bA).eqTrans ?_
  exact mul_pair_congr _ _ _ _ (tower_eval_bound _ _ _ _ _ _ _ _ hq hF hR bP le_eN).eqSymm
    (tower_eval_bound _ _ _ _ _ _ _ _ hq hF hR bA le_aN).eqSymm

#print axioms bound_of_vanish_above
#print axioms tower_tail_bound
#print axioms tower_eval_bound
#print axioms tower_eval_power_step

end LeanProofs.IPRA.Algebra.FiniteSeries
