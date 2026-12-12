import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarCofinalBudget

/-! The source shortness loss pays the projection charge, four
jet-size error units and twice the rounding base at the actual
cofinal cutoffs. All amounts use the weight-base logarithm denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLoss

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open BehrendOriginalPlaces (coefficient l0)
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderAdmissibleConductor (selected_conductor)
open PrimeRemainderAdmissibleMultiple (weightBaseHorizon)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalWeightBase (selected_weight_base)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalOriginalPrimeExponent (SourceData)

def projection (z : SourceData) := pw z.near (num 99)*pw z.baseLogDen (num 4)
def jetError (z : SourceData) := z.placeCount*(z.near*z.base)*(pw z.baseLogNum (num 3)*z.baseLogDen)
def roundingBase (z : SourceData) := z.base*pw z.baseLogDen (num 4)
def allowance (z : SourceData) := z.placeCount*(z.near*z.base)*pw z.baseLogNum (num 4)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem log_lower (M F b : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (wide : Γ ⊢[PRAAx] le (pw two (num 34)) b)
    (paid : Γ ⊢[PRAAx] le (M*b) F) :
    Γ ⊢[PRAAx] le (num 16*F) (logNum M F b) := by
  have lower := (cutoff_log_dyadic_bounds M F b (num 34) (succ (blog b)) hM wide
    (le_of_lt (lt_blog_all b))).andE₁
  have expense := le_trans (mul_le_mul_left M wide) paid
  exact Common.mul_cancel_le Common.one_le_two (by ipra_le! with [lower,mul_le_mul_left two expense])

private theorem absorb (X b f A F : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) (hf : Γ ⊢[PRAAx] le one f)
    (small : Γ ⊢[PRAAx] le (pw X (num 99)) b)
    (logs : Γ ⊢[PRAAx] le (num 16*F) A) :
    Γ ⊢[PRAAx] le (two*(pw X (num 99)*pw F (num 4)+
      num 4*(f*(X*b)*(pw A (num 3)*F))+two*(b*pw F (num 4))))
      (f*(X*b)*pw A (num 4)) := by
  have lo : Γ ⊢[PRAAx] le F A := le_trans (by ipra_le!) logs
  have fourth := le_congr (pw_succ F (num 3)).eqSymm (.eqRefl _)
    (mul_le_mul_right F (pw_le_pw (num 3) lo))
  have mass : Γ ⊢[PRAAx] le one (f*X) := by ipra_pos [hf,hX]
  let E := f*(X*b)*(pw A (num 3)*F)
  have base : Γ ⊢[PRAAx] le (b*pw F (num 4)) E := by
    have scale : Γ ⊢[PRAAx] (f*X)*(b*(pw A (num 3)*F)) ≐ E := by
      change Γ ⊢[PRAAx] _ ≐ f*(X*b)*(pw A (num 3)*F)
      ipra_ring
    have spread := le_congr (one_mul _) scale (mul_le_mul_right (b*(pw A (num 3)*F)) mass)
    exact le_trans (mul_le_mul_left b fourth) spread
  have project := le_trans (mul_le_mul_right (pw F (num 4)) small) base
  have remainder : Γ ⊢[PRAAx] le (two*(pw X (num 99)*pw F (num 4)+num 4*E+
      two*(b*pw F (num 4)))) (num 14*E) := by
    ipra_le! with [mul_le_mul_left two project,mul_le_mul_left (num 4) base]
  have reserve := mul_le_mul_left (f*(X*b)*pw A (num 3)) logs
  have fourthA := congrMul (Prf.eqRefl (Γ := Γ) (f*(X*b))) (pw_succ A (num 3))
  have scale : Γ ⊢[PRAAx] ((f*(X*b)*pw A (num 3))*(num 16*F)) ≐ num 16*E := by
    change Γ ⊢[PRAAx] _ ≐ num 16*(f*(X*b)*(pw A (num 3)*F))
    ipra_ring
  have upper : Γ ⊢[PRAAx] le (num 16*E) (f*(X*b)*pw A (num 4)) :=
    le_congr scale ((by ipra_ring : Γ ⊢[PRAAx]
      f*(X*b)*pw A (num 3)*A ≐ f*(X*b)*(pw A (num 3)*A)).eqTrans fourthA.eqSymm) reserve
  exact le_trans remainder (le_trans (mul_le_mul_right E (show Γ ⊢[PRAAx] le (num 14) (num 16) by ipra_le!)) upper)

variable {Δ : List (Fm PTm 1)}

/-- Even after doubling the sum of the actual source allowances,
the fourth power of the weight-base logarithm pays the expense. -/
theorem cofinal (s : Inputs) (x t B P : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B) :
    let z := data s x t B P
    Δ ⊢[PRAAx] le (two*(projection z+num 4*jetError z+two*roundingBase z)) (allowance z) := by
  intro z
  let config := atNear s x t
  let a := config.geometry.scale
  let u := length z.places
  let c := totalPlaceCount x
  let N := z.far
  let q := z.conductor
  have baseLarge : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t large)
  have scales := selected_scale_separation s x t u c a B srcF srcG baseLarge ratio.andE₁ (le_refl a) ratio.andE₂ hB
  have hx := scales.andE₁
  have near := scales.andE₂.andE₁
  have far := scales.andE₂.andE₂.andE₁
  have hN : Δ ⊢[PRAAx] le x N := le_trans (le_base_pw (Common.one_le_succ (num 999999))) near
  have guards := cofinal_guards s x t baseLarge
  have ha₂ : Δ ⊢[PRAAx] le two a := le_trans (by ipra_le!) guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hx₂ := le_trans (le_trans ha₂ (le_base_pw (show Δ ⊢[PRAAx] le one (nearExponent t) by ipra_pos using [nearExponent])))
    guards.andE₁.andE₁
  have base : Δ ⊢[PRAAx] le N z.base := le_trans (le_base_pw (Common.one_le_succ (num 999999))) far
  have cover : Δ ⊢[PRAAx] le (pw x (num 99)) z.base :=
    le_trans (pw_le_pw_exp hx (by ipra_le!)) (le_trans near base)
  have range : Δ ⊢[PRAAx] le (pw two (num 34)) z.base :=
    le_trans (pw_le_pw (num 34) (le_trans hx₂ hN))
      (le_trans (pw_le_pw_exp (le_trans hx hN) (by ipra_le!)) far)
  have conductor := selected_conductor s x t u c a srcF srcG baseLarge ratio.andE₁ (le_refl a) ratio.andE₂
  have estimates := selected_weight_base s x t u c a B q srcF srcG baseLarge ratio.andE₁ (le_refl a) ratio.andE₂ hB
    conductor.andE₁ conductor.andE₂
  have factorial : Δ ⊢[PRAAx] le (B*z.base) z.baseLogDen :=
    le_trans estimates.andE₂.andE₂.andE₂.andE₁
      (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact (weightBaseHorizon B N))
  have log := log_lower B z.baseLogDen z.base hB range factorial
  have tot := totient_positive s.leftModulus srcF.andE₁
  have hPlaces : Δ ⊢[PRAAx] le one z.placeCount := by
    change Δ ⊢[PRAAx] le one (c*phi s.leftModulus)
    ipra_pos [tot] using [c,totalPlaceCount,coefficient,l0]
  exact absorb x z.base z.placeCount z.baseLogNum z.baseLogDen hx hPlaces cover log

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLoss
