import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchCofinal

/-! The same exceptional prime is bounded above by the 25m-th
power of the original weight base. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLevelUpper

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (integralNumerator integralDenominator piPrecision cofinal_width_reserve)
open FinalLevelPlaceCount (fullCount)
open FinalLevelScaledArgument (discriminant_argument_bounds)
open FinalLevelTargetPower (levelPower scaledExponent weighted_power_bounds)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cutoffWithPrincipal farCutoff windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (normData principalProduct principal_product_bounds)
open PrincipalLevelModulus (progressionModulus)
open private successor_power_strict from
  IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendShellScale

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reflect_power (a b e : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le one e)
    (h : Γ ⊢[PRAAx] le (pw a e) (pw b e)) : Γ ⊢[PRAAx] le a b := by
  ipra_cases (lt_or_le b a) as [excess,ordered] with [hb,he,h]
  · exact le_lt_absurd _ h (lt_of_lt_of_le (successor_power_strict b e hb he) (pw_le_pw e excess))
  · exact ordered

private theorem from_window (m b U V E p R : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b)
    (hV : Γ ⊢[PRAAx] le one V) (hE : Γ ⊢[PRAAx] le one E)
    (cap : Γ ⊢[PRAAx] le U (V*pw (pw b (num 24*m)) E))
    (width : Γ ⊢[PRAAx] le R b)
    (window : Γ ⊢[PRAAx] le (V*pw p E) (U*pw R E)) :
    Γ ⊢[PRAAx] le p (pw b (num 25*m)) := by
  let B := pw b (num 24*m)
  have unroll : Γ ⊢[PRAAx] B*b ≐ pw b (num 24*m+one) :=
    (congrMul (.eqRefl _) (pw_one b).eqSymm).eqTrans (pw_add b _ one).eqSymm
  have grow : Γ ⊢[PRAAx] le (num 24*m+one) (num 25*m) := by ipra_le! with [hm]
  have product := le_trans (le_congr (.eqRefl _) unroll (mul_le_mul_left B width)) (pw_le_pw_exp hb grow)
  have rew : Γ ⊢[PRAAx] (V*pw B E)*pw R E ≐ V*pw (B*R) E :=
    (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl V) (pw_mul_bases B R E).eqSymm)
  have h := le_trans window (le_congr (.eqRefl _) rew (mul_le_mul_right (pw R E) cap))
  exact reflect_power p _ E (pw_one_le hb _) hE
    (Common.mul_cancel_le hV (le_trans h (mul_le_mul_left V (pw_le_pw E product))))

variable {Δ : List (Fm PTm 1)}

theorem cofinal (s : Inputs) (x t D p : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Δ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (Dlo : Δ ⊢[PRAAx] le one D)
    (Dhi : Δ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist) (levelPower (fullCount s.leftModulus x))))
    (pair : Δ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t))
    (window :
      let k := piPrecision s x
      let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
      let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
      let E := levelPower (fullCount s.leftModulus x)
      let W := windowWidth s x t
      Δ ⊢[PRAAx] le (V*pw p E) (U*pw (pw two (succ W)) E)) :
    Δ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 25*nearRank x)) := by
  let k := piPrecision s x
  let P := FinalLevelPiBracket.numerator k
  let T := FinalLevelPiBracket.denominator k
  let U := integralNumerator s x t D T
  let V := integralDenominator s x t P
  let b := cofinalBase s x t
  let W := windowWidth s x t
  let Q := progressionModulus s.leftModulus s.twist x
  let I := principalProduct s.twist Q b W
  let m := nearRank x
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let K := scaledExponent m f
  let u := length (fixedPlaces s x t)
  let w := offWeight x (farCutoff s x t) b
  have cost := cofinal_weight_guards s x t one srcF srcG large orig
  ipra_rcases cost as ⟨hm,hf,d,_,hu,hw,small⟩
  have hb := le_trans hw small
  have width := cofinal_width_reserve s x t srcF srcG (le_trans (le_add_right _ _) large)
  have ws : Δ ⊢[PRAAx] le (succ W) (pw (W+two) two) :=
    le_trans (by ipra_le!) (le_base_pw Common.one_le_two)
  have bEight : Δ ⊢[PRAAx] le (num 8) b := by
    have exp : Δ ⊢[PRAAx] le (num 3) (pw (W+two) two) :=
      le_trans (show Δ ⊢[PRAAx] le (num 3) (num 4) by ipra_le!)
        (le_congr (pw_numeral 2 2) (.eqRefl _) (pw_le_pw two (le_add_left two W)))
    exact le_trans (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two exp)) width
  have pi := FinalLevelPiBracket.size_bounds k (FinalLevelPiBracket.precision_positive (Γ := Δ) K)
  have piLower : Δ ⊢[PRAAx] le T P :=
    le_trans (le_congr (one_mul T) (.eqRefl _) (mul_le_mul_right T Common.one_le_two)) pi.andE₂.andE₁
  have piUpper := le_trans pi.andE₂.andE₂ (mul_le_mul_right T bEight)
  have main := principal_product_bounds s.twist Q b W pair
  have scaled := discriminant_argument_bounds m f b I D P T main.andE₁ main.andE₂ Dlo
    (le_trans Dhi (pw_le_pw E d)) piLower piUpper
  have cap := (weighted_power_bounds m f u b w _ _ hm hb hw small hu scaled.andE₁ scaled.andE₂).andE₂
  have hV : Δ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ (pw_one_le hb _) (pw_one_le (le_trans pi.andE₁ piLower) _)
  have hE : Δ ⊢[PRAAx] le one E := Common.one_le_mul two f Common.one_le_two hf
  exact from_window m b U V E p (pw two (succ W)) (le_trans Common.one_le_two hm) hb hV hE cap
    (le_trans (pw_le_pw_exp Common.one_le_two ws) width) window

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLevelUpper
