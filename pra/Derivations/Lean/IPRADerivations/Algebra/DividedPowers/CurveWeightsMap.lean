import IPRADerivations.Algebra.DividedPowers.CurveMap
import IPRADerivations.Algebra.FiniteSeries.JetWeightsMap

/-! # Weights and coefficient transport of the translated coordinates

Every scalar in the weights may depend on the order. Normalization
on the two computed coordinate tables suffices to commute these
weights with a coefficient homomorphism. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_x_normal {q F R S a b N H i : PTm n}
    (hq : Γ ⊢[PRAAx] le one q)
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] coeffScale q F one (inst2 readX i H) ≐ inst2 readX i H := by
  ipra_cases (zero_or_succ i) as [z,k] with [hq,eqs,hi]
  · ipra_rw [z,readX_row eqs.andE₁] using [subst_coeffScale,subst_inst2]
    exact scalar_zero_vec _ _ _
  · have row := readX_row (curve_equations_at eqs (le_congr k (.eqRefl _) hi))
    ipra_rw [k,row] using [subst_coeffScale,subst_inst2]
    refine (scalar_sum_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _ ?_ (one_product _ _ _ _ _ _ hq))
    ipra_rw [scale_mul _ _ _ _ _ hq,one_mul] using [subst_coeffScale]

theorem curve_x_one (q F R S a b d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let X := sequence readX (succ d) (curveHistory q F R S a b d)
    Γ ⊢[PRAAx] jetScale q F (succ d) one X ≐ X := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetScaleData,subst_sequence,subst_curveHistory]
  refine (jet_scale_body _ _ _ _ _).eqTrans ?_
  exact (scalar_right_congr _ _ _ (sequence_decode readX hi)).eqTrans
    (curve_x_normal hq (curve_history_equations _ _ _ _ _ _ _) (Common.le_of_lt_succ hi))

theorem curve_y_one (q F R S a b d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let Y := sequence readY (succ d) (curveHistory q F R S a b d)
    Γ ⊢[PRAAx] jetScale q F (succ d) one Y ≐ Y := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetScaleData,subst_sequence,subst_curveHistory,pw]
  refine (jet_scale_body _ _ _ _ _).eqTrans ?_
  exact (scalar_right_congr _ _ _ (sequence_decode readY hi)).eqTrans
    (curve_y_normal hq hF hR (curve_history_equations _ _ _ _ _ _ _) (Common.le_of_lt_succ hi))

variable [ModularCoefficients]

theorem jet_map_weights_to {f : PTm 2} (w : PTm 2) {q D R S J r s x N t A B : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (src : Γ ⊢[PRAAx] jetScale q D N one A ≐ A) (dst : Γ ⊢[PRAAx] jetScale q J N one B ≐ B)
    (eq : Γ ⊢[PRAAx] jetMap f N x A ≐ B) :
    Γ ⊢[PRAAx] jetMap f N x (jetWeights w q D N t A) ≐ jetWeights w q J N t B := by
  refine (jet_map_weights_of_one f w _ _ _ _ _ _ _ _ _ _ _ _ hq hq hom src ?_).eqTrans
    (jet_weights_congr w _ _ _ _ eq)
  exact (jet_scale_congr _ _ _ (.eqRefl _) eq).eqTrans (dst.eqTrans eq.eqSymm)

theorem jet_map_curve_weights_y (f w : PTm 2) (q D R S J r s x a b c d t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f (succ d) x
        (jetWeights w q D (succ d) t (sequence readY (succ d) (curveHistory q D R S a b d))) ≐
      jetWeights w q J (succ d) t
        (sequence readY (succ d) (curveHistory q J r s (inst2 f a x) c d)) := by
  have pos := le_trans Common.one_le_two hq
  exact jet_map_weights_to w pos hom
    (curve_y_one _ _ _ _ _ _ _ hq hD hR) (curve_y_one _ _ _ _ _ _ _ hq hJ hr)
    (jet_map_curve_pair f _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hJ hr hom).andE₂

theorem jet_map_curve_weights_x (f w : PTm 2) (q D R S J r s x a b c d t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f (succ d) x
        (jetWeights w q D (succ d) t (sequence readX (succ d) (curveHistory q D R S a b d))) ≐
      jetWeights w q J (succ d) t
        (sequence readX (succ d) (curveHistory q J r s (inst2 f a x) c d)) := by
  have pos := le_trans Common.one_le_two hq
  exact jet_map_weights_to w pos hom
    (curve_x_one _ _ _ _ _ _ _ pos) (curve_x_one _ _ _ _ _ _ _ pos)
    (jet_map_curve_pair f _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hJ hr hom).andE₁

#print axioms jet_map_weights_to
#print axioms curve_x_normal
#print axioms curve_x_one
#print axioms curve_y_one
#print axioms jet_map_curve_weights_y
#print axioms jet_map_curve_weights_x

end LeanProofs.IPRA.Algebra.DividedPowers
