import IPRADerivations.Algebra.FiniteSeries.TowerPower
import IPRADerivations.Algebra.FiniteSeries.UnitTail
import IPRADerivations.Algebra.FiniteSeries.CutAbove

/-! # Evaluating a power of a polynomial jet

If `A` vanishes above `a` and `D·a + 1 < N`, then `A^D` vanishes above `D·a`
and `towerEval … X N (A^D) = (towerEval … X N A)^D` in the packet
(`tower_eval_power`). The induction over `D` carries the degree bound as the
equation `A^D = cutPast … (A^D) (D·a)`, which is quantifier-free. The base is
`towerEval … X N 1 = 1` for `N ≥ 1` (`tower_eval_jet_unit`). -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem tower_eval_jet_unit (q F R S X N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] towerEval q F R S X N (jetUnit q F R S N) ≐ coeffUnit q F R S := by
  have b : Γ ⊢[PRAAx] jetBound q F N (jetUnit q F R S N) (succ zero) :=
    bound_of_vanish_above _ _ _ _ _ (jet_const_vanish_above _ _ _ _)
  have u := unit_square q F R S hq hF hR
  refine (tower_eval_bound _ _ _ _ _ _ _ _ hq hF hR b hN).eqTrans ((tower_eval_succ _ _ _ _ _ _ _).eqTrans ?_)
  refine (sum_congr _ _ (tower_eval_zero _ _ _ _ _ _) ((mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _)
    (jet_unit_at_zero _ _ _ _ _ hN)).eqTrans u)).eqTrans ?_
  exact (sum_congr _ _ (.eqRefl _) u.eqSymm).eqTrans
    ((zero_add_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans u)

theorem cut_past_eq (q F N d : PTm n) {A A' : PTm n} (e : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] cutPast q F N A d ≐ cutPast q F N A' d := by
  ipra_rw [e] using [subst_cutPast]

/-- The degree bound of a power as an equation. -/
theorem power_cut_succ (q F R S N A j d : PTm n)
    (h : Γ ⊢[PRAAx] jetVanishAbove q F N (jetPower q F R S N A (succ j)) d) :
    Γ ⊢[PRAAx] jetPower q F R S N A (succ j) ≐ cutPast q F N (jetPower q F R S N A (succ j)) d := by
  have ps := jet_power_succ (Γ := Γ) q F R S N A j
  have h' := h
  ipra_rw [ps] at h' using [subst_jetVanishAbove]
  have c := cut_of_vanish q F N d _ _ h'
  exact ps.eqTrans (c.eqTrans (cut_past_eq q F N d ps.eqSymm))

/-- The claim of the induction at exponent `j`. -/
def powerEvalFm (q F R S X N A a j : PTm n) : Fm PTm n :=
  (jetPower q F R S N A j ≐ cutPast q F N (jetPower q F R S N A j) (j * a)) ⋏
    (towerEval q F R S X N (jetPower q F R S N A j) ≐ coeffPower q F R S (towerEval q F R S X N A) j)
omit [Coefficients] in
ipra_subst powerEvalFm [subst_jetPower,subst_cutPast,subst_towerEval,subst_coeffPower]

theorem power_eval_zero (q F R S X N A a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] powerEvalFm q F R S X N A a zero := by
  unfold powerEvalFm
  have p0 := jet_power_zero (Γ := Γ) q F R S N A
  have v : Γ ⊢[PRAAx] jetVanishAbove q F N (jetUnit q F R S N) (zero * a) :=
    jet_vanish_above_mono _ _ _ _ (jet_const_vanish_above _ _ _ _) (zero_le _)
  have c := cut_of_vanish q F N (zero * a) _ _ v
  refine .andI (p0.eqTrans (c.eqTrans (cut_past_eq q F N _ p0.eqSymm))) ?_
  exact (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) p0).eqTrans
    ((tower_eval_jet_unit q F R S X N hq hF hR hN).eqTrans (coeff_power_zero _ _ _ _ _).eqSymm)

theorem power_eval_succ (q F R S X N A a j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a) (hs : Γ ⊢[PRAAx] lt (succ (j * a + a)) N)
    (ih : Γ ⊢[PRAAx] powerEvalFm q F R S X N A a j) :
    Γ ⊢[PRAAx] powerEvalFm q F R S X N A a (succ j) := by
  unfold powerEvalFm at ih ⊢
  have hP := vanish_of_cut q F N (j * a) ih.andE₁
  obtain ⟨v, ev⟩ := tower_eval_power_step q F R S X N A j (j * a) a hq hF hR hP hA hs
  have v' : Γ ⊢[PRAAx] jetVanishAbove q F N (jetPower q F R S N A (succ j)) (succ j * a) :=
    jet_vanish_above_mono _ _ _ _ v (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))
  refine .andI (power_cut_succ q F R S N A j _ v') ?_
  exact ev.eqTrans ((mul_pair_congr _ _ _ _ ih.andE₂ (.eqRefl _)).eqTrans (coeff_power_succ _ _ _ _ _ _).eqSymm)

omit [Coefficients] in
theorem power_step_size {a j D N : PTm n} (less : Γ ⊢[PRAAx] lt j D) (size : Γ ⊢[PRAAx] lt (succ (D * a)) N) :
    Γ ⊢[PRAAx] lt (succ (j * a + a)) N := by
  have m : Γ ⊢[PRAAx] le (succ j * a) (D * a) := Common.mul_le_mul less (le_refl a)
  exact le_trans (le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add m (le_refl two))) size

/-- A power of a jet of degree at most `a` is evaluated factor by factor. -/
theorem tower_eval_power (q F R S X N A a D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a) (size : Γ ⊢[PRAAx] lt (succ (D * a)) N) :
    Γ ⊢[PRAAx] powerEvalFm q F R S X N A a D := by
  have hN : Γ ⊢[PRAAx] le one N := le_trans (Common.lt_succ_of_le (zero_le _)) (le_of_lt size)
  have base := power_eval_zero q F R S X N A a hq hF hR hN
  ipra_induct_upto D using [subst_powerEvalFm]
  · exact base
  · ipra_step [ih,less] with [base,hq,hF,hR,hA,size] using [subst_powerEvalFm,subst_jetVanishAbove]
    exact power_eval_succ _ _ _ _ _ _ _ _ (var 0) hq hF hR hA (power_step_size less size) ih

#print axioms tower_eval_jet_unit
#print axioms power_cut_succ
#print axioms tower_eval_power

end LeanProofs.IPRA.Algebra.FiniteSeries
