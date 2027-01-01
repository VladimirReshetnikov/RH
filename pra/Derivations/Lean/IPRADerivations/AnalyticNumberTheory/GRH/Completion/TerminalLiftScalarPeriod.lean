import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramPrice

/-! # Period factor for a single box

The three harmonic upper endpoints come from the principal product,
the denominator of the lower bound on twice π, and the discriminant.
No row factorial or extra level power contributes to this price. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPiBracket (piDen piNum)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open Products (fact)
open RationalLogarithmRate (under under_congr under_one)
open TerminalGainArchCofinal (level)
open TerminalRateDiagramBalance (price)
open TerminalRateDirection (periodAt)
open TerminalRateJetPi (exponent grid_positive)
open TerminalRateJetPrice (centerPos centerNeg diagramClocks)

variable {Γ : List (Fm PTm 1)}

def scalarNumerator (s : Inputs) (x t D i : PTm 1) :=
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t)
  pw (I*piDen i) (levelPower (fullCount s.leftModulus x))*D

def scalarDenominator (s : Inputs) (x i : PTm 1) :=
  pw (two*piNum i) (levelPower (fullCount s.leftModulus x))

theorem scalar_positive (s : Inputs) (x t D M L i : PTm 1)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t D M L)
    (later : Γ ⊢[PRAAx] le (piPrecision s x) i) :
    Γ ⊢[PRAAx] le one (scalarNumerator s x t D i) ⋏ le one (scalarDenominator s x i) := by
  have pi := (grid_positive (exponent s x) i later).andE₂.andE₂
  exact .andI (Common.one_le_mul _ _ (pw_one_le (Common.one_le_mul _ _ clocks.andE₁ pi.andE₂) _)
    clocks.andE₂.andE₁) (pw_one_le pi.andE₁ _)

private theorem reduce_factors (I D p E i : PTm 1) :
    Γ ⊢[PRAAx] TerminalRateDiagramPrice.numerator one I D p E one zero i ≐ pw (I*piDen i) E*D ⋏
      TerminalRateDiagramPrice.denominator p E one zero i ≐ pw (two*piNum i) E := by
  unfold TerminalRateDiagramPrice.numerator TerminalRateDiagramPrice.denominator
  ipra_rw [Common.mul_one_right E,mul_zero E,pw_zero p,pw_base_one E,Common.pw_one D]
  exact .andI (by ipra_ring) (Common.mul_one_right _)

theorem scalar_period (s : Inputs) (x t D M L i : PTm 1)
    (hm : Γ ⊢[PRAAx] le one M)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t D M L)
    (later : Γ ⊢[PRAAx] le (piPrecision s x) i) :
    let E := levelPower (fullCount s.leftModulus x)
    let F := fact L
    let V := periodAt s x t D M L
    let cp := centerPos s x t L
    let cn := centerNeg s x t L
    Γ ⊢[PRAAx] under (scalarNumerator s x t D i) (scalarDenominator s x i) (M*F)
      (ZT.ofNat M*(ZT.ofNat V-ZT.ofNat E*(ZT.ofNat (F+cp)-ZT.ofNat cn))+
        ZT.ofNat (F*(two*E+one))) := by
  intro E F V cp cn
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t)
  let p := level s x t D
  dsimp only [diagramClocks] at clocks
  ipra_rcases clocks as ⟨hI,hD,hp,_,fi,fd,fp,fP,fQ,paid⟩
  have ht := Common.one_le_mul _ _ hm (factorial_positive L)
  have rows : Γ ⊢[PRAAx] under one one (M*F) (ZT.ofNat (M*zero+F*zero)) :=
    under_congr ht (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_lc) (under_one _ ht)
  have direct := TerminalRateDiagramPrice.at_price one I D p E one zero zero zero V zero V M L
    cp cn (exponent s x) i hm hI hD hp later fi fd fp fP fQ rows (by ipra_ring) paid
  have e := reduce_factors (Γ := Γ) I D p E i
  exact under_congr ht e.andE₁ e.andE₂ (.eqRefl _) (by ipra_lc [price]) direct

#print axioms scalar_positive
#print axioms reduce_factors
#print axioms scalar_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
