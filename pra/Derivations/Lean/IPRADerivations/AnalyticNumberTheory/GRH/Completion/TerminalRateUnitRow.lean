import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainDirectionKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound

/-! Only the selected source places contribute to the unit column.
Compare the dense sum at each place with the harmonic Mangoldt mass
at the same cutoff, keeping the selected-place indicator. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 4700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateUnitRow

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (AB AB_at Sw)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open PrimeRemainderPlaceWeights (placeWeight offWeight subst_placeWeight)
open TerminalOriginalPrimeGain (partnerAt selected)
open TerminalOriginalPrimeGainSum (subst_selected)
open TerminalGainMangoldtFold (denseWeighted)
open TerminalGainPlaceColumn (value)
open TerminalGainPlaceCorrection (clipped)
open TerminalGainPlaceFold (denseBody dense_at parameters subst_parameters)
open private dense_weighted_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainMangoldtFold

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem row (w : PTm 2) (d j Q places x N b τ z : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let S := selected places τ
    let p := parameters d Q places x N b (placeWeight S x N b) τ
    Γ ⊢[PRAAx] le (inst2 (denseWeighted denseBody w) j (pairT p z))
      (S*(two*b)*inst2 (AB w) j (pairT N z)) := by
  intro S p
  let W := offWeight x N b
  let R := monus one (selected places (partnerAt Q j τ))
  have unpack := (dense_weighted_at (Γ := Γ) denseBody w j p z).eqTrans
    ((congrMul (dense_at d Q places x N b (placeWeight S x N b) τ j) (.eqRefl _)).eqTrans
      (TerminalGainDirectionKernel.weighted w d j Q places x N b τ z hQ hx hN hb div))
  have twoCap : Γ ⊢[PRAAx] le (monus one (inst2 quadP j d)+inst2 quadM j d) two := by
    ipra_le! with [Common.monus_le_self (Γ := Γ) one (inst2 quadP j d),
      qc_quad_split (Γ := Γ) j d, Common.eqb_le_one (Γ := Γ) (gcd j d) one]
  have hR : Γ ⊢[PRAAx] le R one := Common.monus_le_self _ _
  have clip : Γ ⊢[PRAAx] le (clipped d j b W (fact N)) (two*(quo (fact N) j*b)) :=
    Common.mul_le_mul twoCap (Common.monus_le_self _ _)
  have bound := mul_le_mul_right (Lam w j z)
    (Common.mul_le_mul (mul_le_mul_left S hR) clip)
  refine le_congr unpack.eqSymm ?_ bound
  ipra_rw [AB_at w j N z]
  ipra_ring

private theorem partial_sum (w : PTm 2) (d Q places x N b τ z L : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let S := selected places τ
    let p := parameters d Q places x N b (placeWeight S x N b) τ
    Γ ⊢[PRAAx] le (ap2 (sumF (denseWeighted denseBody w)) L (pairT p z))
      (S*(two*b)*ap2 (sumF (AB w)) L (pairT N z)) := by
  intro S p
  ipra_sum_lin on L [_inside] with [hQ,hx,hN,hb,div]
    using [S,p,subst_parameters,subst_selected,subst_placeWeight]
  exact row w (Syn.shift d) (var 0) (Syn.shift Q) (Syn.shift places) (Syn.shift x)
    (Syn.shift N) (Syn.shift b) (Syn.shift τ) (Syn.shift z) hQ hx hN hb div

theorem at_place (w : PTm 2) (d Q places x N b τ z : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let S := selected places τ
    Γ ⊢[PRAAx] le (value w d Q places x N b (placeWeight S x N b) τ z)
      (S*(two*b)*Sw w N z) := by
  intro S
  have last : Γ ⊢[PRAAx] le (ap2 (sumF (AB w)) N (pairT N z)) (Sw w N z) :=
    le_congr (.eqRefl _) (sum_succ' _ _ _).eqSymm (le_add_right _ _)
  exact le_trans (partial_sum w d Q places x N b τ z N hQ hx hN hb div)
    (mul_le_mul_left _ last)

#print axioms at_place

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateUnitRow
