import IPRADerivations.Algebra.FiniteSeries.MonicSequence
import IPRADerivations.Algebra.FiniteSeries.PolyDerivative
import IPRADerivations.Algebra.FiniteSeries.ScalarPackedEval
import IPRADerivations.Algebra.FiniteSeries.SeparableCertificate
import IPRADerivations.Algebra.FiniteSeries.TowerPowerEval

/-! # Evaluating the derivative of a polynomial power

The bound on the degree of the derivative permits evaluating the product
without losing any terms at the truncation. Only the positive coefficients
of a jet matter for comparison with the derivative of a scalar polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Taking a derivative decreases the support bound by one. -/
theorem jet_bound_derivative (q F N A a : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ a) ≐ A) :
    Γ ⊢[PRAAx] jetBound q F N (polyDeriv q F N A) a :=
  poly_deg_lt_of_trunc q F N _ a hq
    ((poly_trunc_congr q F N (.eqRefl _) (monus_succ_one a).eqSymm).eqTrans
      (poly_deriv_trunc_pred q F N A (succ a) hq hA))

/-- At full support the usual power rule is valid for the evaluated derivative. -/
theorem tower_eval_deriv_power [UnitalCoefficients] (q F R S Y N A a D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (size : Γ ⊢[PRAAx] lt (succ (D * a)) N)
    (hA : Γ ⊢[PRAAx] polyTrunc q F N A (succ a) ≐ A) :
    Γ ⊢[PRAAx] towerEval q F R S Y (D * a) (polyDeriv q F N (jetPower q F R S N A D)) ≐
      coeffScale q F D (coeffMul q F R S
        (coeffPower q F R S (towerEval q F R S Y (succ a) A) (monus D one))
        (towerEval q F R S Y a (polyDeriv q F N A))) := by
  have pos := le_trans Common.one_le_two hq
  let m := monus D one
  have split : Γ ⊢[PRAAx] succ (m * a) + a ≐ succ (D * a) := by
    refine Prf.eqTrans ?_ (congrSucc (congrMul (eq_add_of_le hD) (.eqRefl a))).eqSymm
    unfold m
    ipra_ring
  have room := le_congr split.eqSymm (.eqRefl N) (le_of_lt size)
  have hmN := le_trans (le_add_right (succ (m * a)) a) room
  have ha : Γ ⊢[PRAAx] le a (D * a) :=
    le_congr (one_mul a) (.eqRefl _) (Common.mul_le_mul hD (le_refl a))
  have hm := Common.mul_le_mul (Γ := Γ) (Common.monus_le_self D one) (le_refl a)
  have van : Γ ⊢[PRAAx] jetVanishAbove q F N A a :=
    poly_deg_lt_of_trunc q F N A (succ a) pos hA
  have ev := tower_eval_power q F R S Y N A a m hq hF hR van
    (lt_of_le_of_lt (Common.succ_le_succ hm) size)
  unfold powerEvalFm at ev
  have bm := bound_of_vanish_above q F N _ _ (vanish_of_cut q F N (m * a) ev.andE₁)
  have pow := (tower_eval_bound q F R S Y N _ _ hq hF hR bm hmN).eqSymm.eqTrans ev.andE₂
  have cut := tower_eval_bound q F R S Y N A (succ a) hq hF hR
    (bound_of_vanish_above q F N A a van) (le_trans (Common.succ_le_succ ha) (le_of_lt size))
  have hP := (poly_trunc_congr q F N (.eqRefl (jetPower q F R S N A D))
    (congrSucc (mul_comm D a))).eqTrans (poly_trunc_power_succ q F R S N A a D hq hF hR hA)
  have deriv := poly_deriv_power q F R S N A a D hq hF hR hA
    (le_congr (congrSucc (mul_comm D a)) (.eqRefl N) (le_of_lt size))
  refine (tower_eval_bound q F R S Y N _ _ hq hF hR
    (jet_bound_derivative q F N _ _ pos hP) (le_of_lt (le_of_lt size))).eqSymm.eqTrans ?_
  refine (tower_eval_congr q F R S (.eqRefl Y) (.eqRefl N) deriv).eqTrans ?_
  refine (tower_eval_scale q F R S Y N D _ pos hF).eqTrans (scalar_right_congr q F D ?_)
  refine (tower_eval_jet_mul q F R S Y N _ _ _ _ hq hF hR room bm
    (jet_bound_derivative q F N A a pos hA)).eqTrans ?_
  exact mul_pair_congr q F R S (pow.eqTrans (coeff_power_congr q F R S cut (.eqRefl m))) (.eqRefl _)

/-- The constant term can be changed freely before taking a derivative. -/
theorem tower_eval_deriv_prefix [MonicCoefficients] (q F R S Y N J a A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha : Γ ⊢[PRAAx] lt a N)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift a) ⟶
      entry (Syn.shift J) (succ (var 0)) ≐ coeffScale (Syn.shift q) (Syn.shift F)
        (entry (Syn.shift A) (succ (var 0))) (basis (Syn.shift q) (Syn.shift F) zero))) :
    Γ ⊢[PRAAx] towerEval q F R S Y a (polyDeriv q F N J) ≐ packedDeriv q F R S Y (succ a) A := by
  refine Prf.eqTrans ?_ (packed_deriv_as_eval q F R S Y a a A (le_trans Common.one_le_two hq)
    (le_refl a)).eqSymm
  unfold towerEval towerTail packedEval
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR,ha] using [subst_crossData,subst_polyDeriv,subst_derivativeSequence]
  ipra_scope i sh Δ shifting [q,F,R,S,Y,N,J,a,A]
  have pos := le_trans Common.one_le_two hq
  have hs : Δ ⊢[PRAAx] lt (succ i) N' := lt_of_le_of_lt hi ha
  have e := (poly_deriv_at q' F' N' J' i (le_of_lt hs) hs).eqTrans
    ((scalar_right_congr q' F' (succ i) (rows.allOpen.wk.impE hi)).eqTrans
      (scale_mul q' F' (succ i) (entry A' (succ i)) _ pos))
  refine (tower_summand _ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) e).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (scalar_right_congr _ _ _ (power_mul_basis q' F' R' S' Y' i hq hF hR)).eqTrans ?_
  exact (scale_scalar_congr _ _ _ (derivative_sequence_at a' A' i hi).eqSymm).eqTrans
    (monic_eval_term _ _ _ _ _ _ _).eqSymm

/-- Once the base coefficients are scalars, both factors can be read
directly from their original packed presentation. -/
theorem scalar_power_derivative [MonicCoefficients] [UnitalCoefficients]
    (q F R S Y N A a D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (size : Γ ⊢[PRAAx] lt (succ (D * a)) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N A) a) :
    Γ ⊢[PRAAx] towerEval q F R S Y (D * a) (polyDeriv q F N (scalarImage q F N (scalarPow N A D))) ≐
      coeffScale q F D (coeffMul q F R S
        (coeffPower q F R S (packedEval q F R S Y (succ a) A) (monus D one))
        (packedDeriv q F R S Y (succ a) A)) := by
  have pos := le_trans Common.one_le_two hq
  have ha : Γ ⊢[PRAAx] le a (D * a) :=
    le_congr (one_mul a) (.eqRefl _) (Common.mul_le_mul hD (le_refl a))
  have haN : Γ ⊢[PRAAx] lt a N := lt_of_le_of_lt ha (le_of_lt size)
  have tr := poly_trunc_of_red_deg q F N _ (succ a) pos (scalar_image_reduced q F N A pos)
    (bound_of_vanish_above q F N _ a hA)
  have img := jet_power_image q F R S N A D hq hF hR
  refine (tower_eval_congr q F R S (.eqRefl Y) (.eqRefl (D*a))
    (poly_deriv_congr q F N img.eqSymm)).eqTrans ?_
  refine (tower_eval_deriv_power q F R S Y N _ a D hq hF hR hD size tr).eqTrans ?_
  refine scalar_right_congr q F D (mul_pair_congr q F R S
    (coeff_power_congr q F R S (tower_eval_packed q F R S Y (succ a) N A hq hF hR haN) (.eqRefl _)) ?_)
  refine tower_eval_deriv_prefix q F R S Y N _ a A hq hF hR haN ?_
  ipra_enter [hi] with [haN] using [subst_scalarImage,subst_entry,subst_coeffScale,subst_basis]
  exact scalar_image_at _ _ _ _ _ (lt_of_le_of_lt hi haN)

#print axioms tower_eval_deriv_power
#print axioms tower_eval_deriv_prefix
#print axioms scalar_power_derivative

end LeanProofs.IPRA.Algebra.FiniteSeries
