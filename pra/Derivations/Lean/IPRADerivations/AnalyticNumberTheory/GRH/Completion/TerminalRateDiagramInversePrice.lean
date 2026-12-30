import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramPrice

/-! # The inverse diagram price

All factorials and both denominator factors of the period use the
lower harmonic estimates. The power of the correction from replacing
the lower endpoint for twice π pays for the total number of boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 4150000
set_option maxRecDepth 45600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramPrice

open_ipra

open LeanProofs.IPRA.Analysis
open FinalLevelPiBracket (piDen piNum precision)
open GammaEulerMesh (factorial_positive)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open RationalLogarithmRate (under under_congr under_harmonic_powers under_harmonic_ratio
  under_of_power under_ratio_power under_reciprocal_harmonic under_weaken power change_scale)
open TerminalRateJetPi (grid_positive under_pi)

variable {Γ : List (Fm PTm 1)}

def inversePrice (M F R E S h d P cp cn X : PTm 1) :=
  ZT.ofNat M*(ZT.ofNat (E*d*P)-ZT.ofNat (R+E*h*P)+
    ZT.ofNat (E*S)*(ZT.ofNat (F+cp)-ZT.ofNat cn))+
    ZT.ofNat (F*(E*S+E*d)+M*F*E*X)

theorem inverse_at_price (Z I D p E S h d R J V M L cp cn k i X : PTm 1)
    (hm : Γ ⊢[PRAAx] le one M) (hi : Γ ⊢[PRAAx] le one I)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le one k) (size : Γ ⊢[PRAAx] le S (k*X))
    (later : Γ ⊢[PRAAx] le (precision k) i)
    (fi : Γ ⊢[PRAAx] le (M*succ I) L) (fd : Γ ⊢[PRAAx] le (M*succ D) L)
    (fp : Γ ⊢[PRAAx] le (M*succ p) L)
    (fP : Γ ⊢[PRAAx] le (M*succ (FinalLevelPiBracket.numerator (precision k))) L)
    (fQ : Γ ⊢[PRAAx] le (M*succ (FinalLevelPiBracket.denominator (precision k))) L)
    (rows : Γ ⊢[PRAAx] under one Z (fact L) (-ZT.ofNat J))
    (sum : Γ ⊢[PRAAx] R ≐ E*J+S*V)
    (paid : let P := FinalLevelPiBracket.numerator (precision k)
      let Q := FinalLevelPiBracket.denominator (precision k)
      Γ ⊢[PRAAx] E*cn+E*logNum M (fact L) P+V ≐
        E*(fact L+cp)+(E*(logNum M (fact L) I+logNum M (fact L) Q)+logNum M (fact L) D)) :
    Γ ⊢[PRAAx] under (denominator p E S d i) (numerator Z I D p E S h i) (M*fact L)
      (inversePrice M (fact L) R E S h d (logNum M (fact L) p) cp cn X) := by
  let P := FinalLevelPiBracket.numerator (precision k)
  let Q := FinalLevelPiBracket.denominator (precision k)
  let F := fact L
  let T := M*F
  let H := E*S
  have hf := factorial_positive (Γ := Γ) L
  have ht := Common.one_le_mul _ _ hm hf
  ipra_rcases grid_positive k i later as ⟨hP,hQ,hn,_⟩
  have lower (a : PTm 1) (ha : Γ ⊢[PRAAx] le one a) (fit : Γ ⊢[PRAAx] le (M*succ a) L) :
      Γ ⊢[PRAAx] under one a T (-ZT.ofNat (M*logNum M F a)) :=
    change_scale hf ht (under_reciprocal_harmonic ha hm fit) (by ipra_lc [logNum,F,T])
  have factor : Γ ⊢[PRAAx] under one Z T (-ZT.ofNat (M*J)) :=
    change_scale hf ht rows (by ipra_lc [T])
  have ratio : Γ ⊢[PRAAx] under P Q T
      (ZT.ofNat (M*logNum M F P+F)-ZT.ofNat (M*logNum M F Q)) :=
    under_harmonic_ratio hm hP hQ fP fQ
  have period := RationalLogarithmRate.product ht (lower I hi fi) ratio
  have lev : Γ ⊢[PRAAx] under (pw p (E*d)) (pw p (E*h)) T
      (ZT.ofNat (E*d)*ZT.ofNat (M*logNum M F p+F)-
        ZT.ofNat (E*h)*ZT.ofNat (M*logNum M F p)) :=
    under_harmonic_powers (E*d) (E*h) hm hp hp fp fp
  have first := RationalLogarithmRate.product ht (power E ht factor) (power H ht period)
  have whole := RationalLogarithmRate.product ht
    (RationalLogarithmRate.product ht first (power S ht (lower D hD fd))) lev
  have raw : Γ ⊢[PRAAx] under (pw P H*pw p (E*d))
      (pw Z E*pw (I*Q) H*pw D S*pw p (E*h)) T
      (ZT.ofNat M*(ZT.ofNat (E*d*logNum M F p)-ZT.ofNat (R+E*h*logNum M F p)+
        ZT.ofNat H*(ZT.ofNat (F+cp)-ZT.ofNat cn))+ZT.ofNat (F*(H+E*d))) := by
    refine under_congr ht ?_ (.eqRefl _) (.eqRefl _) ?_ whole
    · ipra_rw [pw_base_one E,pw_base_one S,one_mul P]
      ipra_ring
    · ipra_lc [H,F,P,Q] 𝔞 M*natEq sum + 𝔞 (M*S)*natEq paid
  have pos : Γ ⊢[PRAAx] le one (denominator p E S d i) :=
    Common.one_le_mul _ _ (pw_one_le hn _) (pw_one_le hp _)
  apply under_of_power k hk ht
  refine under_weaken ht (under_ratio_power (D := numerator Z I D p E S h i) k H ht pos raw
    (under_pi k i T later ht) ?_) ?_
  · dsimp only [denominator,numerator,H,P,Q]
    ipra_pow_eq
  · ipra_zle [inversePrice,H,F,T] 𝔞 (M*F*E)*sl size

#print axioms inverse_at_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramPrice
