import IPRADerivations.Algebra.DividedPowers.CurveThetaMap
import IPRADerivations.Algebra.DividedPowers.CurveWeightsMap

/-! # Map weighted theta tables through a change of coefficients

For a homomorphism sending b to c, transporting the theta column
commutes with any row weights. The initial row is the unit, and
later rows are scalar multiples, so every row is normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_t_normal {q F R S a b N H i : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] coeffScale q F one (inst2 readT i H) ≐ inst2 readT i H := by
  ipra_cases (zero_or_succ i) as [z,k] with [hq,hF,hR,eqs,hi]
  · ipra_rw [z,readT_row eqs.andE₁] using [subst_coeffScale,subst_inst2]
    exact coeff_unit_one _ _ _ _ hq hF hR
  · have row := readT_row (curve_equations_at eqs (le_congr k (.eqRefl _) hi))
    ipra_rw [k,row] using [subst_coeffScale,subst_inst2]
    unfold nextT
    ipra_rw [scale_mul _ _ _ _ _ (le_trans Common.one_le_two hq),one_mul] using [subst_coeffScale]

theorem curve_t_one (q F R S a b d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let T := sequence readT (succ d) (curveHistory q F R S a b d)
    Γ ⊢[PRAAx] jetScale q F (succ d) one T ≐ T := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetScaleData,subst_sequence,subst_curveHistory,pw]
  refine (jet_scale_body _ _ _ _ _).eqTrans ?_
  exact (scalar_right_congr _ _ _ (sequence_decode readT hi)).eqTrans
    (curve_t_normal hq hF hR (curve_history_equations _ _ _ _ _ _ _) (Common.le_of_lt_succ hi))

variable [ModularCoefficients]

private theorem mapped_v_history (f : PTm 2) (q D R S J r s x a b c d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) (bc : Γ ⊢[PRAAx] inst2 f b x ≐ c) :
    Γ ⊢[PRAAx] readerMappedThrough f readV x (curveHistory q D R S a b d)
      (curveHistory q J r s (inst2 f a x) c d) d := by
  have ha := curve_history_equations (Γ := Γ) q D R S a b d
  have hb := curve_history_equations (Γ := Γ) q J r s (inst2 f a x) c d
  exact curve_map_v_rows hom bc ha hb (curve_map_prefix hq hD hR hJ hr hom ha hb)

theorem jet_map_curve_v (f : PTm 2) (q D R S J r s x a b c d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) (bc : Γ ⊢[PRAAx] inst2 f b x ≐ c) :
    Γ ⊢[PRAAx] jetMap f (succ d) x (sequence readV (succ d) (curveHistory q D R S a b d)) ≐
      sequence readV (succ d) (curveHistory q J r s (inst2 f a x) c d) :=
  jet_map_reader (mapped_v_history f _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hJ hr hom bc)

theorem jet_map_curve_t (f : PTm 2) (q D R S J r s x a b c d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) (bc : Γ ⊢[PRAAx] inst2 f b x ≐ c) :
    Γ ⊢[PRAAx] jetMap f (succ d) x (sequence readT (succ d) (curveHistory q D R S a b d)) ≐
      sequence readT (succ d) (curveHistory q J r s (inst2 f a x) c d) :=
  jet_map_reader (curve_map_t_rows (le_trans Common.one_le_two hq) hom
    (curve_history_equations _ _ _ _ _ _ _) (curve_history_equations _ _ _ _ _ _ _)
    (mapped_v_history f _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hJ hr hom bc))

theorem jet_map_curve_weights_t (f w : PTm 2) (q D R S J r s x a b c d t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) (bc : Γ ⊢[PRAAx] inst2 f b x ≐ c) :
    Γ ⊢[PRAAx] jetMap f (succ d) x
        (jetWeights w q D (succ d) t (sequence readT (succ d) (curveHistory q D R S a b d))) ≐
      jetWeights w q J (succ d) t
        (sequence readT (succ d) (curveHistory q J r s (inst2 f a x) c d)) :=
  jet_map_weights_to w (le_trans Common.one_le_two hq) hom
    (curve_t_one _ _ _ _ _ _ _ hq hD hR) (curve_t_one _ _ _ _ _ _ _ hq hJ hr)
    (jet_map_curve_t f _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hJ hr hom bc)

#print axioms curve_t_normal
#print axioms curve_t_one
#print axioms jet_map_curve_v
#print axioms jet_map_curve_t
#print axioms jet_map_curve_weights_t

end LeanProofs.IPRA.Algebra.DividedPowers
