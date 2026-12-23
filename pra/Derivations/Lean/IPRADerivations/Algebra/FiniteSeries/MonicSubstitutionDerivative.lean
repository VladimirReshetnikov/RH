import IPRADerivations.Algebra.FiniteSeries.MonicMultiplicationTrace
import IPRADerivations.Algebra.FiniteSeries.MonicSubstitutionCoefficients
import IPRADerivations.Algebra.FiniteSeries.TowerDerivativeEvaluation

/-! # The derivative and trace of a scalar monic substitution

In the packet with relation `f(t)^D − p·u` put `X = f(t)`. Evaluating the
derivative at `t` gives `D·X^(D−1)·f′(t)`. This computes the multiplication
trace by a single top coordinate, even when `D` is not a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation generator_relation_lt)
open MonicCoefficients (monic_unit_action monic_eval_self monicMultiplicationTrace monic_multiplication_trace)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- If the lower coefficients differ by a scalar and the leading
coefficients agree, both polynomials give the same derivative. -/
theorem tower_eval_deriv_scalar_offset (q F R S Y N P M p u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hFN : Γ ⊢[PRAAx] lt F N)
    (low : Γ ⊢[PRAAx] coeffScale q F one P ≐ coeffAdd q F
      (coeffScale q F p (coeffScale q F u (coeffUnit q F zero zero))) M)
    (top : Γ ⊢[PRAAx] entry (scalarImage q F N P) F ≐ coeffScale q F (entry M F) (basis q F zero)) :
    Γ ⊢[PRAAx] towerEval q F R S Y F (polyDeriv q F N (scalarImage q F N P)) ≐
      packedDeriv q F R S Y (succ F) M := by
  refine tower_eval_deriv_prefix q F R S Y N _ F M hq hF hR hFN ?_
  ipra_enter [hi] with [hq,hFN,low,top] using
    [subst_coeffScale,subst_coeffAdd,subst_coeffUnit,subst_scalarImage,subst_entry,subst_basis]
  ipra_scope i sh Δ shifting [q,F,N,P,M,p,u]
  have bound : Δ ⊢[PRAAx] le (succ i) F' := hi
  ipra_cases (lt_or_eq_of_le bound) as [lt,eq] with [hq,hFN,low,top]
  · have pos := le_trans Common.one_le_two hq
    have hz := scalar_unit_off_origin q' F' p' u' (succ i) hq lt (Common.one_le_succ i)
    have rems := offset_zero_coordinate _ _ _ _ _ _ low lt hz
    refine (scalar_image_at _ _ _ _ _ (lt_of_lt_of_le lt (le_of_lt hFN))).eqTrans ?_
    refine (coeff_scale_rem _ _ _ _ pos).eqTrans ?_
    exact (scale_scalar_congr _ _ _ rems).eqTrans (coeff_scale_rem _ _ _ _ pos).eqSymm
  · exact (entry_congr (.eqRefl _) eq).eqTrans
      (top.eqTrans (scale_scalar_congr _ _ _ (entry_congr (.eqRefl _) eq.eqSymm)))

/-- The derivative of the relation read as a normalized coefficient vector. -/
theorem monic_substitution_derivative (q F N A D a S p u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (hD : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage q F N A) a ≐ basis q F zero) :
    let Z := coeffScale q F p (coeffScale q F u (coeffUnit q F zero zero))
    let R := generatorRelation q F (substitutionVector q F N A D Z)
    let t := basis q F one
    let X := packedEval q F R S t (succ a) A
    Γ ⊢[PRAAx] coeffScale q F one (derivativeSequence F (monicWordSeq q F R (succ F))) ≐
      coeffScale q F D (coeffMul q F R S (coeffPower q F R S X (monus D one))
        (packedDeriv q F R S t (succ a) A)) := by
  intro Z R t X
  let : UnitalCoefficients := ⟨monic_unit_action⟩
  let P := scalarPow N A D
  let M := monicWordSeq q F R (succ F)
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ pos
  have sizeD := lt_congr (congrSucc hFD.eqSymm) (.eqRefl N) size
  have low := monic_substitution_low q F N A D Z hq hF (le_of_lt (le_of_lt size))
    (coeff_scale_one_scale q F p _ pos)
  have img := jet_power_image q F R S N A D hq hF1 hR
  have lead := power_top q F R S N _ a D hq hF1 hR hA top sizeD
  unfold powerTopFm at lead
  have head : Γ ⊢[PRAAx] entry (scalarImage q F N P) F ≐ coeffScale q F (entry M F) (basis q F zero) :=
    (entry_congr img.eqSymm hFD.eqSymm).eqTrans (lead.eqTrans ((scale_one_basis q F R S hq hF1 hR).eqSymm.eqTrans
      (scale_scalar_congr q F _ (monic_word_seq_top q F R (succ F) (le_refl _)).eqSymm)))
  refine (monic_eval_self q F R S (derivativeSequence F M) hq hF hR).eqSymm.eqTrans ?_
  refine (packed_deriv_as_eval q F R S t F F M pos (le_refl F)).eqSymm.eqTrans ?_
  refine (tower_eval_deriv_scalar_offset q F R S t N P M p u hq hF1 hR (le_of_lt size) low head).eqSymm.eqTrans ?_
  exact (tower_eval_congr q F R S (.eqRefl t) hFD.eqSymm (.eqRefl _)).eqTrans
    (scalar_power_derivative q F R S t N A a D hq hF1 hR hD sizeD hA)

/-- Multiplication removes the coordinate normalization on the derivative sequence. -/
theorem monic_substitution_derivative_mul (q F N f D a S p u Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (hD : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N f) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage q F N f) a ≐ basis q F zero) :
    let Z := coeffScale q F p (coeffScale q F u (coeffUnit q F zero zero))
    let R := generatorRelation q F (substitutionVector q F N f D Z)
    let t := basis q F one
    let X := packedEval q F R S t (succ a) f
    let A := coeffScale q F D (packedDeriv q F R S t (succ a) f)
    Γ ⊢[PRAAx] coeffMul q F R S Y (derivativeSequence F (monicWordSeq q F R (succ F))) ≐
      coeffMul q F R S A (coeffMul q F R S (coeffPower q F R S X (monus D one)) Y) := by
  intro Z R t X A
  let M := derivativeSequence F (monicWordSeq q F R (succ F))
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ pos
  have eq := monic_substitution_derivative q F N f D a S p u hq hF hFD size hD hA top
  refine (one_product q F R S Y M pos).eqSymm.eqTrans ?_
  refine (coeff_scalar_right q F R S one Y M pos hF1).eqSymm.eqTrans ?_
  refine (mul_pair_congr q F R S (.eqRefl Y) eq).eqTrans ?_
  refine (coeff_scalar_right q F R S D Y _ pos hF1).eqTrans ?_
  refine Prf.eqTrans ?_ (coeff_scalar_left q F R S D (packedDeriv q F R S t (succ a) f)
    (coeffMul q F R S (coeffPower q F R S X (monus D one)) Y) pos).eqSymm
  refine scalar_right_congr q F D ((coeff_mul_comm q F R S Y _ pos hF1).eqTrans ?_)
  exact (coeff_mul_assoc q F R S _ _ Y hq hF1 hR).eqTrans
    (coeff_mul_assoc_swap12 q F R S _ _ Y hq hF1 hR)

/-- One coordinate of a weighted product gives the full multiplication trace. -/
theorem monic_substitution_trace (q F N f D a S p u Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (hD : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N f) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage q F N f) a ≐ basis q F zero) :
    let Z := coeffScale q F p (coeffScale q F u (coeffUnit q F zero zero))
    let R := generatorRelation q F (substitutionVector q F N f D Z)
    let t := basis q F one
    let X := packedEval q F R S t (succ a) f
    let A := coeffScale q F D (packedDeriv q F R S t (succ a) f)
    Γ ⊢[PRAAx] entry (coeffMul q F R S A (coeffMul q F R S (coeffPower q F R S X (monus D one)) Y))
      (pred F) ≐ monicMultiplicationTrace q F R S Y := by
  intro Z R t X A
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ (le_trans Common.one_le_two hq)
  have e := monic_substitution_derivative_mul q F N f D a S p u Y hq hF hFD size hD hA top
  exact (entry_congr e.eqSymm (.eqRefl (pred F))).eqTrans
    (monic_multiplication_trace q F R S Y hq (le_trans Common.one_le_two hF) hR)

#print axioms tower_eval_deriv_scalar_offset
#print axioms monic_substitution_derivative
#print axioms monic_substitution_derivative_mul
#print axioms monic_substitution_trace

end LeanProofs.IPRA.Algebra.FiniteSeries
