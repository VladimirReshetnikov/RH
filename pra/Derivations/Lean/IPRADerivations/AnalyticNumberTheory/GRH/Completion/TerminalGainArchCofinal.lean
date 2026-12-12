import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchCompensation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchJetBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelCofinalPower

/-! Apply the source's marked jet compensation at the actual selected
exceptional prime and at a common later harmonic observation. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchCofinal

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (integralNumerator integralDenominator piPrecision)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower scaledExponent)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel
  (cofinalBase cofinal_cutoff_bounds cutoffWithPrincipal farCutoff windowWidth)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (normData principalProduct principal_product_bounds)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (intervalAvailable intervalRow selectInterval)
open PrincipalLevelSplitRoot (betaReal betaImag)
open TerminalGainArchCompensation (compensated scaled_log)
open TerminalGainArchLevelReadback (lower)
open private logarithm from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarCofinalBudget
open FinalLevelPowerWindow (upper)
open FinalLevelRationalCutoff (roundUp)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem floors (a b c d e M L : PTm n)
    (h : Γ ⊢[PRAAx] le (M*(a+b+c+d+e)) L) :
    Γ ⊢[PRAAx] le (M*a) L ⋏ le (M*b) L ⋏ le (M*c) L ⋏ le (M*d) L ⋏ le (M*e) L := by
  ipra_split! <;> exact le_trans (mul_le_mul_left M (by ipra_le!)) h

private theorem mesh_positive (a f K E M : PTm n)
    (hf : Γ ⊢[PRAAx] le one f)
    (h : Γ ⊢[PRAAx] le (a+(num 15*f+K+E+two+num 23*E)) M) :
    Γ ⊢[PRAAx] le one M := by
  have fPos : Γ ⊢[PRAAx] le one (num 15*f) := by ipra_pos [hf]
  have room : Γ ⊢[PRAAx] le (num 15*f) (a+(num 15*f+K+E+two+num 23*E)) := by ipra_le!
  exact le_trans fPos (le_trans room h)

variable {Δ : List (Fm PTm 1)}

def level (s : Inputs) (x t D : PTm 1) :=
  let k := piPrecision s x
  let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
  let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
  let E := levelPower (fullCount s.leftModulus x)
  let W := windowWidth s x t
  selectInterval (progressionModulus s.leftModulus s.twist x) (roundUp U V E) (upper U V E W)

/-- Availability of the original interval for the selected level prime. -/
def levelAvailable (s : Inputs) (x t D : PTm 1) : Fm PTm 1 :=
  let k := piPrecision s x
  let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
  let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
  let E := levelPower (fullCount s.leftModulus x)
  let W := windowWidth s x t
  intervalAvailable (progressionModulus s.leftModulus s.twist x) (roundUp U V E) (upper U V E W)

/-- Use the same prime and the same lower π bracket in both powered
window bounds. -/
theorem chosen_window (s : Inputs) (x t D : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Δ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (Dlo : Δ ⊢[PRAAx] le one D)
    (Dhi : Δ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist) (levelPower (fullCount s.leftModulus x))))
    (pair : Δ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t))
    (supply : Δ ⊢[PRAAx] levelAvailable s x t D) :
    let k := piPrecision s x
    let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
    let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
    let E := levelPower (fullCount s.leftModulus x)
    let Q := progressionModulus s.leftModulus s.twist x
    let W := windowWidth s x t
    let p := level s x t D
    Δ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le U (V*pw p E) ⋏ le (V*pw p E) (U*pw (pw two (succ W)) E) := by
  intro k U V E Q W p
  let T := FinalLevelPiBracket.denominator k
  let P := FinalLevelPiBracket.numerator k
  let K := scaledExponent (nearRank x) (fullCount s.leftModulus x)
  let b := cofinalBase s x t
  have pi := FinalLevelPiBracket.size_bounds k (FinalLevelPiBracket.precision_positive (Γ := Δ) K)
  have low : Δ ⊢[PRAAx] le T P :=
    le_trans (le_congr (one_mul T) (.eqRefl _) (mul_le_mul_right T Common.one_le_two)) pi.andE₂.andE₁
  have cut := FinalLevelCofinalPower.cofinal_width_reserve s x t srcF srcG (le_trans (le_add_right _ _) large)
  have hExp : Δ ⊢[PRAAx] le (num 3) (pw (W+two) two) :=
    le_trans (show Δ ⊢[PRAAx] le (num 3) (num 4) by ipra_le!)
      (le_congr (pw_numeral 2 2) (.eqRefl _) (pw_le_pw two (le_add_left two W)))
  have b₈ : Δ ⊢[PRAAx] le (num 8) b :=
    le_trans (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hExp)) cut
  exact FinalLevelCofinalPower.final_level_at_integral_discriminant s x t D P T srcF srcG large orig
    pi.andE₁ Dlo Dhi low (le_trans pi.andE₂.andE₂ (mul_le_mul_right T b₈)) pair supply

/-- This is the original level compensation at the computed two
weights and the original prime. The prime-window existence input
is exactly the input of the existing final-level selector. -/
theorem at_selected_level (s : Inputs) (x t B D M L : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Δ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (hB : Δ ⊢[PRAAx] le one B)
    (Dlo : Δ ⊢[PRAAx] le one D)
    (Dhi : Δ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist) (levelPower (fullCount s.leftModulus x))))
    (pair : Δ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t))
    (supply :
      let k := piPrecision s x
      let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
      let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
      let E := levelPower (fullCount s.leftModulus x)
      let W := windowWidth s x t
      Δ ⊢[PRAAx] intervalAvailable (progressionModulus s.leftModulus s.twist x) (roundUp U V E) (upper U V E W))
    (clock :
      let b := cofinalBase s x t
      let m := nearRank x
      let f := fullCount s.leftModulus x
      let E := levelPower f
      Δ ⊢[PRAAx] le (x*b+(num 15*f+scaledExponent m f+E+two+num 23*E)) M)
    (horizon :
      let k := piPrecision s x
      let b := cofinalBase s x t
      let W := windowWidth s x t
      let Q := progressionModulus s.leftModulus s.twist x
      let I := principalProduct s.twist Q b W
      let P := FinalLevelPiBracket.numerator k
      let T := FinalLevelPiBracket.denominator k
      let U := integralNumerator s x t D T
      let V := integralDenominator s x t P
      let E := levelPower (fullCount s.leftModulus x)
      Δ ⊢[PRAAx] le (M*(fact (x*b)+I*T+(U+V*pw (level s x t D) E)+pw b (num 22)+pw b E)) L) :
    let k := piPrecision s x
    let b := cofinalBase s x t
    let a := x*b
    let m := nearRank x
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let F := fact L
    let G := logNum M F b
    let u := length (fixedPlaces s x t)
    let w := offWeight x (farCutoff s x t) b
    let A := u*G+monus f u*logNum M F w
    let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
    let C := E*(logNum M F I+logNum M F (FinalLevelPiBracket.denominator k))+logNum M F D
    let Z := E*logNum M F (FinalLevelPiBracket.numerator k)
    Δ ⊢[PRAAx] le (f*E*m*(logNum M F (fact a)+a*F)+E*m*a*A+f*a*m*C)
      (f*E*m*a*logNum M F a+f*a*E*logNum M F (level s x t D)+f*a*m*Z+num 32*(f*E*a)*G) := by
  intro k b a m f E F G u w A I C Z
  let P := FinalLevelPiBracket.numerator k
  let T := FinalLevelPiBracket.denominator k
  let U := integralNumerator s x t D T
  let V := integralDenominator s x t P
  let p := level s x t D
  let Q := progressionModulus s.leftModulus s.twist x
  let W := windowWidth s x t
  let K := scaledExponent m f
  have largePlaces : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have guards := cofinal_weight_guards s x t B srcF srcG large orig
  have hw := guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hb := le_trans hw guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hm := le_trans Common.one_le_two guards.andE₁
  have hf := guards.andE₂.andE₁
  have pi := FinalLevelPiBracket.size_bounds k (FinalLevelPiBracket.precision_positive (Γ := Δ) K)
  have piRatio : Δ ⊢[PRAAx] le T P := by
    have den : Δ ⊢[PRAAx] le T (two*T) :=
      le_congr (one_mul T) (.eqRefl _) (mul_le_mul_right T Common.one_le_two)
    exact le_trans den pi.andE₂.andE₁
  have win := chosen_window s x t D srcF srcG large orig Dlo Dhi pair supply
  have paid := floors (fact a) (I*T) (U+V*pw p E) (pw b (num 22)) (pw b E) M L horizon
  have hM := mesh_positive a f K E M hf clock
  have pPrime := prime_of_test win.andE₁.andE₁
  have hp : Δ ⊢[PRAAx] le one p := le_trans Common.one_le_two pPrime.andE₁
  have main := principal_product_bounds s.twist Q b W pair
  have low := lower m f u b w I D P T p M L hM hb hw
    (le_trans (pw_one_le hb _) main.andE₁) Dlo (le_trans pi.andE₁ piRatio) pi.andE₁ hp
    paid.andE₂.andE₁ paid.andE₂.andE₂.andE₁ win.andE₂.andE₂.andE₁
  have high := scaled_log b I D P T E M L hM hb main.andE₂
    (le_trans Dhi (pw_le_pw E guards.andE₂.andE₂.andE₁)) (le_trans pi.andE₁ piRatio) piRatio
    paid.andE₂.andE₂.andE₂.andE₁ paid.andE₂.andE₂.andE₂.andE₂
  have atJet := TerminalGainArchJetBudget.cofinal s x t B p M L srcF srcG largePlaces hB
    (le_trans (le_add_right _ _) clock) paid.andE₁
  have cut := cofinal_cutoff_bounds s x t srcF srcG largePlaces
  have inB : Δ ⊢[PRAAx] le (M*b) F :=
    le_trans (mul_le_mul_left M (le_base_pw (Common.one_le_succ (num 21))))
      (le_trans paid.andE₂.andE₂.andE₂.andE₁ (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L))
  have weight := logarithm M F (conductor s.leftModulus x) (farCutoff s x t)
    hM cut.andE₂.andE₁ (le_trans cut.andE₂.andE₁ cut.andE₂.andE₂.andE₁) cut.andE₂.andE₂.andE₁ inB
  have placed : Δ ⊢[PRAAx] le (two*m*A+pred m*C)
      (E*logNum M F p+num 15*f*G+pred m*Z+(num 15*f+K+E+two)*quo F M) := by
    refine le_congr ?_ ?_ low
    · dsimp only [C,K,scaledExponent,E,A,F,G,T]
      ipra_ring
    · dsimp only [Z,K,scaledExponent,E,F,P]
      ipra_ring
  exact compensated m f a A (logNum M F (fact a)) (logNum M F a) (logNum M F p) G C Z F M
    hm hf weight atJet high placed (le_trans (le_add_left _ _) clock)

#print axioms at_selected_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchCofinal
