import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Foundations.StandardModel.StandardArithmetic

/-!
# Exact common denominator for the report's signed-bin weights

Every positive bin index divides the factorial of the report cutoff. Its
square clears both the reciprocal and the reciprocal-square weights, so
they can be used in the natural score fold without rounding.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinWeights

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive factorial_quotient)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_one_iff lt_bit_zero_of_le)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Common (congrSg)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open StandardArithmetic (holds_le holds_lt eval_mul eval_zero)
open StandardGaussianFiniteFolds (eval_numeral)
open QuarticTaylorContour (weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightDenominator (J : PTm n) : PTm n := fact (succ J)*fact (succ J)

def weightNumerator (J H j : PTm n) : PTm n :=
  let F := fact (succ J)
  let q := quo F j
  let b := ltBit j H
  eqb j zero*(num 8*weightDenominator J)+
    sg j*(b*(two*F*q)+monus one b*(num 4*H*(q*q)))

ipra_subst weightDenominator [fact, subst_ap2, PTm.subst_succ, PTm.subst_zero]
ipra_subst weightNumerator [fact, subst_ap2, subst_ltBit, subst_weightDenominator, quo, sg, eqb,
  PTm.subst_num, PTm.subst_zero, PTm.subst_succ]

theorem weight_denominator_positive (J : PTm n) : Γ ⊢[PRAAx] le one (weightDenominator J) :=
  Common.one_le_mul _ _ (factorial_positive _) (factorial_positive _)

theorem weight_numerator_at_zero (J H j : PTm n) (h : Γ ⊢[PRAAx] j ≐ zero) :
    Γ ⊢[PRAAx] weightNumerator J H j ≐ num 8*weightDenominator J := by
  unfold weightNumerator
  have zeroPart := (congrSg h).eqTrans sg_zero
  exact (add_eq_of_right_zero (mul_eq_zero_of_left zeroPart)).eqTrans
    (mul_eq_of_left_one (eqb_of_eq h))

private theorem weight_numerator_positive_index (J H j : PTm n) (pos : Γ ⊢[PRAAx] le one j) :
    let F := fact (succ J)
    let q := quo F j
    let b := ltBit j H
    Γ ⊢[PRAAx] weightNumerator J H j ≐ b*(two*F*q)+monus one b*(num 4*H*(q*q)) := by
  intro F q b
  unfold weightNumerator
  exact (add_eq_of_left_zero (mul_eq_zero_of_left (eqb_zero_of_gt (b := zero) pos))).eqTrans
    (mul_eq_of_left_one (Common.sg_of_one_le pos))

/-- Below the transition the positive weight uses the first power of the
integer quotient. This holds even when the bin index exceeds the cutoff. -/
theorem weight_below (J H j : PTm n) (pos : Γ ⊢[PRAAx] le one j)
    (below : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] weightNumerator J H j ≐ (two*fact (succ J))*quo (fact (succ J)) j := by
  have bit := (lt_bit_one_iff j H).iffMpr below
  have off := (congrMonus (.eqRefl one) bit).eqTrans (le_refl one)
  refine (weight_numerator_positive_index J H j pos).eqTrans ?_
  exact (add_eq_of_right_zero (mul_eq_zero_of_left off)).eqTrans (mul_eq_of_left_one bit)

theorem weight_numerator_below (J H j : PTm n) (pos : Γ ⊢[PRAAx] le one j)
    (below : Γ ⊢[PRAAx] lt j H) (hi : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] j*weightNumerator J H j ≐ two*weightDenominator J := by
  have factor := factorial_quotient _ _ pos (le_trans hi (le_succ_self J))
  ipra_lc [weightDenominator] 𝔞 j * natEq (weight_below J H j pos below) +
    𝔞 (two * fact (succ J)) * natEq factor

/-- At and above the transition, the scaled weight uses the square of the
rounded multiple. This remains exact even when the index exceeds the cutoff. -/
theorem weight_square_above (J H j : PTm n) (pos : Γ ⊢[PRAAx] le one j) (above : Γ ⊢[PRAAx] le H j) :
    let q := quo (fact (succ J)) j
    Γ ⊢[PRAAx] (j*j)*weightNumerator J H j ≐ (num 4*H)*((j*q)*(j*q)) := by
  dsimp only
  have bit := lt_bit_zero_of_le above
  refine (congrMul (.eqRefl (j*j)) (weight_numerator_positive_index J H j pos)).eqTrans ?_
  ipra_rw [Common.monus_one_of_zero bit, bit]
  ipra_ring

theorem weight_numerator_above (J H j : PTm n) (pos : Γ ⊢[PRAAx] le one j)
    (above : Γ ⊢[PRAAx] le H j) (hi : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] (j*j)*weightNumerator J H j ≐ (num 4*H)*weightDenominator J := by
  have factor := factorial_quotient _ _ pos (le_trans hi (le_succ_self J))
  exact (weight_square_above J H j pos above).eqTrans
    (congrMul (.eqRefl _) (congrMul factor factor))

/-- The encoded weight agrees with the original piecewise real weight at
every live bin occurrence; the sign has no effect on its coefficient. -/
theorem read_weight (J H j : PTm n) (e : Fin n → ℕ) (hi : termValue j e ≤ termValue J e) :
    (termValue (weightNumerator J H j) e : ℝ)/termValue (weightDenominator J) e =
      weight (termValue H e) (termValue j e) := by
  let v := termValue j e
  let u := termValue H e
  let D := termValue (weightDenominator J) e
  let P := termValue (weightNumerator J H j) e
  have dPos : (0 : ℝ) < D := Nat.cast_pos.mpr
    ((holds_le one (weightDenominator J) e).1
      (naturalTerms_sound (weight_denominator_positive (Γ := []) J) e (by simp)))
  by_cases zeroIndex : v = 0
  · have exactEq := naturalTerms_sound
      (weight_numerator_at_zero (Γ := [j ≐ zero]) J H j Prf.hyp0) e (by
        intro A hA
        simp only [List.mem_singleton] at hA
        subst A
        exact zeroIndex)
    change termValue (weightNumerator J H j) e = termValue (num 8*weightDenominator J) e at exactEq
    have eval : P = 8*D := by simpa only [P, D, eval_mul, eval_numeral] using exactEq
    change (P : ℝ)/D = weight u v
    rw [weight, ite_eq_left zeroIndex, eval]
    push_cast
    exact mul_div_cancel_right₀ _ dPos.ne'
  · have vp : 0 < v := Nat.pos_of_ne_zero zeroIndex
    have vpReal : (0 : ℝ) < v := Nat.cast_pos.mpr vp
    by_cases below : v < u
    · let Δ : List (Fm PTm n) := [le one j, lt j H, le j J]
      have exactEq := naturalTerms_sound
        (weight_numerator_below (Γ := Δ) J H j Prf.hyp0 Prf.hyp1 ((Prf.hyp0 : [le j J] ⊢[PRAAx] le j J).wk.wk)) e (by
          intro A hA
          simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hA
          rcases hA with h | h | h <;> subst A
          · exact (holds_le one j e).2 vp
          · exact (holds_lt j H e).2 below
          · exact (holds_le j J e).2 hi)
      change termValue (j*weightNumerator J H j) e = termValue (two*weightDenominator J) e at exactEq
      have eval : (v : ℝ)*P = 2*(D : ℝ) := by
        exact_mod_cast (show v*P = 2*D from by
          simpa only [v, P, D, eval_mul, two, one, StandardArithmetic.eval_succ, eval_zero] using exactEq)
      rw [weight, ite_eq_right zeroIndex, ite_eq_left below]
      apply (div_eq_div_iff dPos.ne' vpReal.ne').2
      nlinarith
    · have above := Nat.le_of_not_gt below
      let Δ : List (Fm PTm n) := [le one j, le H j, le j J]
      have exactEq := naturalTerms_sound
        (weight_numerator_above (Γ := Δ) J H j Prf.hyp0 Prf.hyp1 ((Prf.hyp0 : [le j J] ⊢[PRAAx] le j J).wk.wk)) e (by
          intro A hA
          simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hA
          rcases hA with h | h | h <;> subst A
          · exact (holds_le one j e).2 vp
          · exact (holds_le H j e).2 above
          · exact (holds_le j J e).2 hi)
      change termValue ((j*j)*weightNumerator J H j) e =
        termValue ((num 4*H)*weightDenominator J) e at exactEq
      have eval : ((v : ℝ)*(v : ℝ))*P = (4*(u : ℝ))*D := by
        exact_mod_cast (show (v*v)*P = (4*u)*D from by
          simpa only [v, u, P, D, eval_mul, eval_numeral] using exactEq)
      rw [weight, ite_eq_right zeroIndex, ite_eq_right below]
      apply (div_eq_div_iff dPos.ne' (pow_ne_zero _ vpReal.ne')).2
      nlinarith

#print axioms weight_square_above

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinWeights
