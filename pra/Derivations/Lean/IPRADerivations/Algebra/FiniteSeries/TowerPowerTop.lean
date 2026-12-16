import IPRADerivations.Algebra.FiniteSeries.TowerPowerEval
import IPRADerivations.Algebra.FiniteSeries.MonicCoefficients

/-! # The top coefficient of a power of a monic jet

If `A` vanishes above `a` and its coefficient at `a` is the unit `basis 0`,
then `A^D` has coefficient `basis 0` at `D·a` (`power_top`), whenever
`D·a + 1 < N`. The step reads the top of a product as the product of the tops
(`ProductTop.jet_mul_top`), with the degree bound of `A^j` taken from
`tower_eval_power`. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] [MonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The top coefficient of `A^j` at `j·a`. -/
def powerTopFm (q F R S N A a j : PTm n) : Fm PTm n :=
  entry (jetPower q F R S N A j) (j * a) ≐ basis q F zero
omit [Coefficients] [MonicCoefficients] in
ipra_subst powerTopFm [subst_entry,subst_jetPower,subst_basis]

theorem basis_square (q F R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (basis q F zero) (basis q F zero) ≐ basis q F zero := by
  have ub := MonicCoefficients.unit_basis q F R S hq hF hR
  exact (mul_pair_congr _ _ _ _ ub.eqSymm ub.eqSymm).eqTrans ((unit_square q F R S hq hF hR).eqTrans ub)

theorem power_top_zero (q F R S N A a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] powerTopFm q F R S N A a zero := by
  unfold powerTopFm
  have z : Γ ⊢[PRAAx] zero * a ≐ zero := by ipra_ring
  exact (entry_congr (jet_power_zero q F R S N A) z).eqTrans ((jet_unit_at_zero q F R S N hN).eqTrans
    (MonicCoefficients.unit_basis q F R S hq hF hR))

theorem power_top_succ (q F R S N A a j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a) (top : Γ ⊢[PRAAx] entry A a ≐ basis q F zero)
    (hP : Γ ⊢[PRAAx] jetVanishAbove q F N (jetPower q F R S N A j) (j * a))
    (hs : Γ ⊢[PRAAx] lt (j * a + a) N) (ih : Γ ⊢[PRAAx] powerTopFm q F R S N A a j) :
    Γ ⊢[PRAAx] powerTopFm q F R S N A a (succ j) := by
  unfold powerTopFm at ih ⊢
  have pos := le_trans Common.one_le_two hq
  have idx : Γ ⊢[PRAAx] succ j * a ≐ j * a + a := by ipra_ring
  refine (entry_congr (jet_power_succ q F R S N A j) idx).eqTrans ?_
  refine (jet_mul_top q F R S N _ A (j * a) a pos hP hA hs).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ ih top).eqTrans (basis_square q F R S hq hF hR)

omit [Coefficients] [MonicCoefficients] in
theorem power_cut_size {a j D N : PTm n} (less : Γ ⊢[PRAAx] lt j D) (size : Γ ⊢[PRAAx] lt (succ (D * a)) N) :
    Γ ⊢[PRAAx] lt (succ (j * a)) N := by
  have m : Γ ⊢[PRAAx] le (j * a) (D * a) := Common.mul_le_mul (le_of_lt less) (le_refl a)
  exact le_trans (le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add m (le_refl two))) size

theorem power_top_step (q F R S N A a j D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a) (top : Γ ⊢[PRAAx] entry A a ≐ basis q F zero)
    (less : Γ ⊢[PRAAx] lt j D) (size : Γ ⊢[PRAAx] lt (succ (D * a)) N)
    (ih : Γ ⊢[PRAAx] powerTopFm q F R S N A a j) :
    Γ ⊢[PRAAx] powerTopFm q F R S N A a (succ j) := by
  have cut := tower_eval_power q F R S zero N A a j hq hF hR hA (power_cut_size less size)
  unfold powerEvalFm at cut
  have hP := vanish_of_cut q F N (j * a) cut.andE₁
  exact power_top_succ q F R S N A a j hq hF hR hA top hP (le_of_lt (power_step_size less size)) ih

/-- A power of a jet with unit top has unit top. -/
theorem power_top (q F R S N A a D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a) (top : Γ ⊢[PRAAx] entry A a ≐ basis q F zero)
    (size : Γ ⊢[PRAAx] lt (succ (D * a)) N) :
    Γ ⊢[PRAAx] powerTopFm q F R S N A a D := by
  have hN : Γ ⊢[PRAAx] le one N := le_trans (Common.lt_succ_of_le (zero_le _)) (le_of_lt size)
  have base := power_top_zero q F R S N A a hq hF hR hN
  ipra_induct_upto D using [subst_powerTopFm]
  · exact base
  · ipra_step [ih,less] with [base,hq,hF,hR,hA,top,size] using
      [subst_powerTopFm,subst_jetVanishAbove,subst_entry,subst_basis]
    exact power_top_step _ _ _ _ _ _ _ (var 0) _ hq hF hR hA top less size ih

#print axioms power_top

end LeanProofs.IPRA.Algebra.FiniteSeries
