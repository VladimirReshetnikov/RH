import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivative
import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalAllCoefficientPerturbation

/-! # Coefficient perturbation of the actual finite Horner derivative -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalHornerDerivativePerturbation

open_ipra
open GaussianRationalAllCoefficientPerturbation (coefficientErrors coefficient_error_at subst_coefficientErrors)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (horner horner_zero qzero)
open GaussianRationalHornerDerivative (derivativePrefix prefixF prefix_zero prefix_succ evaluate)
open GaussianRationalHornerLipschitz
  (geometric geometric_zero geometric_succ geometric_affine weighted weighted_zero weighted_affine)
open GaussianRationalHornerPerturbation
  (affine_difference horner_difference_succ bounded_sum_same_den bounded_weaken)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "length" => Foundations.SequenceComposition.length

def prefixErrors (C D z N R A B k : PTm n) : Fm PTm n := le k (succ N) ⟶
  (distanceBounded (horner C z k) (horner D z k) (A*geometric R k) B ⋏
   distanceBounded (derivativePrefix C z k) (derivativePrefix D z k) (A*weighted R k) B)

ipra_subst prefixErrors

private theorem errors_zero (C D z N R A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] prefixErrors C D z N R A B zero := by
  let Δ := le zero (succ N) :: Γ
  have e := GaussianRationalPowerDifference.distance_refl_zero (Γ := Δ) qzero B hB.wk
  refine .impI (.andI ?_ ?_)
  · exact distance_congr (horner_zero _ _).eqSymm (horner_zero _ _).eqSymm
      ((congrMul (.eqRefl _) (geometric_zero _)).eqTrans (mul_zero _)).eqSymm (.eqRefl _) e
  · exact distance_congr (prefix_zero _ _).eqSymm (prefix_zero _ _).eqSymm
      ((congrMul (.eqRefl _) (weighted_zero _)).eqTrans (mul_zero _)).eqSymm (.eqRefl _) e

private theorem errors_step (C D z N R A B k : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] bounded z R one)
    (coeff : Γ ⊢[PRAAx] coefficientErrors C D N A B)
    (ih : Γ ⊢[PRAAx] prefixErrors C D z N R A B k) :
    Γ ⊢[PRAAx] prefixErrors C D z N R A B (succ k) := by
  refine .impI ?_
  let Δ := le (succ k) (succ N) :: Γ
  have hk : Δ ⊢[PRAAx] le k N := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0
  have range : Δ ⊢[PRAAx] le k (succ N) := le_trans (le_succ_self k) Prf.hyp0
  have old := ih.wk.impE range
  have coeffAt := coefficient_error_at C D N A B k coeff.wk hk
  have val := bounded_sum_same_den _ _ _ _ B hB.wk (bounded_product_one_right hB.wk old.andE₁ hz.wk) coeffAt
  have valCost : Δ ⊢[PRAAx] A*geometric R k*R+A ≐ A*geometric R (succ k) :=
    (by ipra_ring : Δ ⊢[PRAAx] A*geometric R k*R+A ≐ A*(R*geometric R k+one)).eqTrans
      (congrMul (.eqRefl _) (geometric_affine _ _).eqSymm)
  refine .andI (bound_congr (horner_difference_succ _ _ _ _).eqSymm valCost (.eqRefl _) val) ?_
  have grow : Δ ⊢[PRAAx] le (A*geometric R k) (A*geometric R (succ k)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) (geometric_succ _ _)).eqSymm
      (mul_le_mul_left A (le_add_right _ _))
  have oldVal := bounded_weaken _ _ _ B hB.wk grow old.andE₁
  have der := bounded_sum_same_den _ _ _ _ B hB.wk (bounded_product_one_right hB.wk old.andE₂ hz.wk) oldVal
  have derCost : Δ ⊢[PRAAx] A*weighted R k*R+A*geometric R (succ k) ≐ A*weighted R (succ k) :=
    (by ipra_ring : Δ ⊢[PRAAx] A*weighted R k*R+A*geometric R (succ k) ≐ A*(R*weighted R k+geometric R (succ k))).eqTrans
      (congrMul (.eqRefl _) (weighted_affine _ _).eqSymm)
  have law := (qsub_congr (prefix_succ (Γ := Δ) C z k) (prefix_succ D z k)).eqTrans
    (affine_difference _ _ _ _ _)
  exact bound_congr law.eqSymm derCost (.eqRefl _) der

/-- Applying the original derivative at the same rational argument
multiplies the coefficient error by its computed weighted power sum. -/
theorem derivative_coefficient_error (C D z N R A B : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hD : Γ ⊢[PRAAx] length D ≐ succ N)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] bounded z R one)
    (coeff : Γ ⊢[PRAAx] coefficientErrors C D N A B) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C z) (evaluate D z) (A*weighted R (succ N)) B := by
  let sh (u : PTm n) := Syn.shift u
  let Δ := Γ.map Fm.shift
  have coeffs : Δ ⊢[PRAAx] coefficientErrors (sh C) (sh D) (sh N) (sh A) (sh B) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_coefficientErrors] using coeff.shift
  have z' : Δ ⊢[PRAAx] bounded (sh z) (sh R) one := GaussianRationalMetric.shift_bounded_one hz
  have b' : Δ ⊢[PRAAx] le one (sh B) := Order.shift_one_le hB
  have all : Γ ⊢[PRAAx] .all (prefixErrors (sh C) (sh D) (sh z) (sh N) (sh R) (sh A) (sh B) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, ⟨le_QF _ _, le_QF _ _⟩⟩) [sh, subst_prefixErrors]
    · exact errors_zero C D z N R A B hB
    · exact errors_step (sh C) (sh D) (sh z) (sh N) (sh R) (sh A) (sh B) (var 0) b'.wk z'.wk coeffs.wk Prf.hyp0
  have result : Γ ⊢[PRAAx] prefixErrors C D z N R A B (succ N) := by
    ipra_simpa_inst [sh, subst_prefixErrors] using all.allE (succ N)
  exact distance_congr (congrAp3 prefixF hC.eqSymm (.eqRefl _) (.eqRefl _))
    (congrAp3 prefixF hD.eqSymm (.eqRefl _) (.eqRefl _)) (.eqRefl _) (.eqRefl _)
    (result.impE (le_refl _)).andE₂

end LeanProofs.IPRA.Analysis.GaussianRationalHornerDerivativePerturbation
