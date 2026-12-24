import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmDyadic
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmReprice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetPrice

/-! # The price of replacing the lower endpoint for twice π

The original precision pays a factor of two on the powered ratio
to any later quadrature sample. Keeping that power gives a bound
on the new reciprocal jet product at the original logarithm scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetPi

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPiBracket (piDen piNum later_grid_bounds later_power_bounds precision
  precision_positive size_bounds)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower scaledExponent)
open GammaEulerMesh (factorial_positive)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open Products (fact)
open RationalLogarithmRate (under under_mono under_two change_scale under_ratio_power)
open TerminalRateJetPrice (numerator denominator weight charge)
open TerminalRateJetReciprocal (jetProduct)
open private rank from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSchedule

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grid_positive (k j : PTm n) (hj : Γ ⊢[PRAAx] le (precision k) j) :
    let r := precision k
    Γ ⊢[PRAAx] le one (FinalLevelPiBracket.numerator r) ⋏
      le one (FinalLevelPiBracket.denominator r) ⋏ le one (two*piNum j) ⋏ le one (piDen j) := by
  intro r
  have size := size_bounds r (precision_positive (Γ := Γ) k)
  have hp := le_trans size.andE₁ (le_trans
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two)) size.andE₂.andE₁)
  have hd : Γ ⊢[PRAAx] le one (piDen j) := factorial_positive _
  have hy := le_trans (Common.one_le_mul _ _ hp hd) (later_grid_bounds r j hj).andE₁
  exact .andI hp (.andI size.andE₁ (.andI (OrderTactics.one_le_of_mul_right hy) hd))

/-- At any positive denominator the logarithmic charge for the entire
powered correction is one. -/
theorem under_pi (k j T : PTm n) (hj : Γ ⊢[PRAAx] le (precision k) j)
    (ht : Γ ⊢[PRAAx] le one T) :
    let r := precision k
    Γ ⊢[PRAAx] under (pw (FinalLevelPiBracket.denominator r*(two*piNum j)) k)
      (pw (FinalLevelPiBracket.numerator r*piDen j) k) T (ZT.ofNat T) := by
  intro r
  ipra_rcases grid_positive k j hj as ⟨hp,hq,hn,hd⟩
  have lo := pw_one_le (Common.one_le_mul _ _ hp hd) k
  have hi := pw_one_le (Common.one_le_mul _ _ hq hn) k
  have rate := under_mono (.andI hi lo) under_two (le_congr (Common.mul_one_right _).eqSymm
    (mul_comm _ _) (later_power_bounds k j hj).andE₂)
  exact change_scale (le_refl one) ht rate (by ipra_lc)

private theorem align (b w u v E I D P Q A B : PTm n) :
    let K := E*(u*b+v*w)
    Γ ⊢[PRAAx] pw A K*(jetProduct b w u v E I D Q*pw (P*B) K) ≐
      jetProduct b w u v E I D B*(pw P K*pw (Q*A) K) := by
  dsimp only [jetProduct]
  ipra_pow_eq

variable {Δ : List (Fm PTm 1)}

def exponent (s : Inputs) (x : PTm 1) := scaledExponent (nearRank x) (fullCount s.leftModulus x)

theorem exponent_lower (s : Inputs) (x t : PTm 1) (left : s.leftModulus = num 18480)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Δ ⊢[PRAAx] le one (pw x (num 6)) ⋏ le (pw x (num 6)) (exponent s x) := by
  have h := rank s x t large
  have hx := le_trans (Common.one_le_succ (num 7)) h.andE₂
  have hd : Δ ⊢[PRAAx] le one s.leftModulus := by rw [left]; exact Common.one_le_succ _
  have six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have hp : Δ ⊢[PRAAx] le one (pred (nearRank x)) :=
    Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_two_le h.andE₁) h.andE₁)
  have room := SpreadNeighborOrdinaryRank.place_floor s.leftModulus x hd six hx
  refine .andI (pw_one_le hx _) (le_trans (pw_le_pw_exp hx (by ipra_le!)) (le_trans room ?_))
  ipra_le! with [hp] using [exponent,scaledExponent,levelPower]

def laterNumerator (s : Inputs) (x t j : PTm 1) :=
  pw (two*piNum j) (levelPower (fullCount s.leftModulus x)*weight s x t)

def laterDenominator (s : Inputs) (x t D j : PTm 1) :=
  let u := length (fixedPlaces s x t)
  let f := fullCount s.leftModulus x
  let b := cofinalBase s x t
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
  jetProduct b (offWeight x (farCutoff s x t) b) u (monus f u) (levelPower f) I D (piDen j)

theorem at_sample (s : Inputs) (x t B D M L j : PTm 1)
    (hm : Δ ⊢[PRAAx] le one M) (hj : Δ ⊢[PRAAx] le (piPrecision s x) j)
    (h : Δ ⊢[PRAAx] under (numerator s x t) (denominator s x t D) (M*fact L) (charge s x t B D M L)) :
    let p := exponent s x
    let K := levelPower (fullCount s.leftModulus x)*weight s x t
    Δ ⊢[PRAAx] under (pw (laterNumerator s x t j) p) (pw (laterDenominator s x t D j) p) (M*fact L)
      (ZT.ofNat p*charge s x t B D M L+ZT.ofNat K*ZT.ofNat (M*fact L)) := by
  intro p K
  let b := cofinalBase s x t
  let u := length (fixedPlaces s x t)
  let f := fullCount s.leftModulus x
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
  have ht := Common.one_le_mul _ _ hm (factorial_positive L)
  have pos : Δ ⊢[PRAAx] le one (laterNumerator s x t j) :=
    pw_one_le (grid_positive p j hj).andE₂.andE₂.andE₁ K
  exact under_ratio_power p K ht pos h (under_pi p j _ hj ht)
    (align b (offWeight x (farCutoff s x t) b) u (monus f u) (levelPower f) I D
      (FinalLevelPiBracket.numerator (piPrecision s x)) (FinalLevelPiBracket.denominator (piPrecision s x))
      (two*piNum j) (piDen j))

#print axioms grid_positive
#print axioms under_pi
#print axioms exponent_lower
#print axioms at_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetPi
