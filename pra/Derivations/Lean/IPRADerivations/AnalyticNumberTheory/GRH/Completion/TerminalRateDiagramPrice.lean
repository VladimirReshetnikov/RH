import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicRatio
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetPi

/-! # A logarithmic bound for the short diagram product

The period occurs with a positive sign, so its factor involving twice
π is reciprocal. Replacing the lower endpoint by any later sample
reduces this factor before exponentiation. Only the positive level
power contributes a rounding error. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramPrice

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPiBracket (piDen piNum later_grid_bounds precision)
open GammaEulerMesh (factorial_positive)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open RationalLogarithmRate (under under_congr under_harmonic_powers under_harmonic_ratio
  under_mono under_nat_harmonic power)
open TerminalRateDiagramBalance (price)
open TerminalRateJetPi (grid_positive)

variable {Γ : List (Fm PTm 1)}

def numerator (Z I D p E S h i : PTm 1) :=
  pw Z E*pw (I*piDen i) (E*S)*pw D S*pw p (E*h)

def denominator (p E S d i : PTm 1) :=
  pw (two*piNum i) (E*S)*pw p (E*d)

/-- The row product Z and the sum J of its factorial logarithms
use the original mesh. Only the old π endpoints require a clock. -/
theorem at_price (Z I D p E S h d n R J V M L cp cn k i : PTm 1)
    (hm : Γ ⊢[PRAAx] le one M) (hi : Γ ⊢[PRAAx] le one I)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le one p)
    (later : Γ ⊢[PRAAx] le (precision k) i)
    (fi : Γ ⊢[PRAAx] le (M*succ I) L) (fd : Γ ⊢[PRAAx] le (M*succ D) L)
    (fp : Γ ⊢[PRAAx] le (M*succ p) L)
    (fP : Γ ⊢[PRAAx] le (M*succ (FinalLevelPiBracket.numerator (precision k))) L)
    (fQ : Γ ⊢[PRAAx] le (M*succ (FinalLevelPiBracket.denominator (precision k))) L)
    (rows : Γ ⊢[PRAAx] under Z one (M*fact L) (ZT.ofNat (M*J+fact L*n)))
    (sum : Γ ⊢[PRAAx] R ≐ E*J+S*V)
    (paid : let P := FinalLevelPiBracket.numerator (precision k)
      let Q := FinalLevelPiBracket.denominator (precision k)
      Γ ⊢[PRAAx] E*cn+E*logNum M (fact L) P+V ≐
        E*(fact L+cp)+(E*(logNum M (fact L) I+logNum M (fact L) Q)+logNum M (fact L) D)) :
    Γ ⊢[PRAAx] under (numerator Z I D p E S h i) (denominator p E S d i) (M*fact L)
      (price M (fact L) R E S n h d (logNum M (fact L) p) cp cn) := by
  let P := FinalLevelPiBracket.numerator (precision k)
  let Q := FinalLevelPiBracket.denominator (precision k)
  have ht := Common.one_le_mul _ _ hm (factorial_positive L)
  ipra_rcases grid_positive k i later as ⟨hP,hQ,hn,hq⟩
  have ratio : Γ ⊢[PRAAx] under (piDen i) (two*piNum i) (M*fact L)
      (ZT.ofNat (M*logNum M (fact L) Q+fact L)-ZT.ofNat (M*logNum M (fact L) P)) :=
    under_mono (.andI hq hn) (under_harmonic_ratio hm hQ hP fQ fP)
      (le_congr (mul_comm _ _) (mul_comm _ _) (later_grid_bounds _ _ later).andE₁)
  have upper (x : PTm 1) (hx : Γ ⊢[PRAAx] le one x) (fit : Γ ⊢[PRAAx] le (M*succ x) L) :
      Γ ⊢[PRAAx] under x one (M*fact L) (ZT.ofNat (M*logNum M (fact L) x+fact L)) :=
    under_nat_harmonic hx hm fit
  have period := under_congr ht (.eqRefl _) (one_mul _) (.eqRefl _) (ZT.derive rfl)
    (RationalLogarithmRate.product ht (upper I hi fi) ratio)
  have level : Γ ⊢[PRAAx] under (pw p (E*h)) (pw p (E*d)) (M*fact L)
      (ZT.ofNat (E*h)*ZT.ofNat (M*logNum M (fact L) p+fact L)-
        ZT.ofNat (E*d)*ZT.ofNat (M*logNum M (fact L) p)) :=
    under_harmonic_powers (E*h) (E*d) hm hp hp fp fp
  have first := RationalLogarithmRate.product ht (power E ht rows) (power (E*S) ht period)
  have whole := RationalLogarithmRate.product ht
    (RationalLogarithmRate.product ht first (power S ht (upper D hD fd))) level
  refine under_congr ht (.eqRefl _) ?_ (.eqRefl _) ?_ whole
  · unfold denominator
    ipra_rw [pw_base_one E,pw_base_one S]
    ipra_ring
  · ipra_lc [price,P,Q] 𝔞 M*natEq sum.eqSymm + 𝔞 (M*S)*natEq paid.eqSymm

#print axioms at_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramPrice
