import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceGain
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGainSum
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.FactorialExcess

/-! # Read the prime gain from the two column counts

At a unit representative `τ` the original target charges the long
order only in class one and the source weight at every site. Both
rows use the same partner. A factorial clears their positive parts
even for a prime power past the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.NaturalMinimum (masked_monus removed)
open FactorialExcess (factorial_excess)
open PrimeRemainderPlaceWeights (placeWeight weight_cap place_weight_bounds)
open TerminalLocalPrimeGain (multiplicity row positivePart)
open TerminalOriginalPrimeGain (partner selected gainRow)
open TerminalOriginalPrimeGainSum (classOneMask)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem rows_read (d p e N c Y W V m : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] (c ≐ zero) ⋎ (c ≐ one))
    (hY : Γ ⊢[PRAAx] le Y (N*V)) (hW : Γ ⊢[PRAAx] le W (N*V)) :
    Γ ⊢[PRAAx] pw p e*(c*row d p e Y V (fact N)+m*row d p e W V (fact N)) ≐
      multiplicity d p e*fact N*excess (pw p e) (c*Y) W V m := by
  let u := multiplicity d p e
  have hq := pw_one_le hp e
  unfold row positivePart excess
  ipra_lc 𝔞 (c*u)*natEq (factorial_excess _ _ _ _ hq hY) +
    𝔞 (m*u)*natEq (factorial_excess _ _ _ _ hq hW) +
    𝔞 (u*fact N)*natEq (masked_monus c Y (pw p e*V) hc)

/-- The two summands of `gainNumerator` at one representative and
one exponent, before multiplication by the unit mask and lift count. -/
def siteGain (d p e q Q places x N b m τ : PTm k) :=
  let W := placeWeight (selected places τ) x N b
  classOneMask q τ*gainRow d p e Q places x N b (x*b) τ +
    m*gainRow d p e Q places x N b W τ

ipra_subst siteGain [TerminalOriginalPrimeGainSum.subst_classOneMask,
  TerminalOriginalPrimeGainSum.subst_gainRow,TerminalOriginalPrimeGainSum.subst_selected,
  PrimeRemainderPlaceWeights.subst_placeWeight]

theorem site_gain_read (d p e q Q places x N b m τ : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let A := classOneMask q τ*(x*b)
    let W := placeWeight (selected places τ) x N b
    let V := placeWeight (selected places (partner Q p e τ)) x N b
    Γ ⊢[PRAAx] pw p e*siteGain d p e q Q places x N b m τ ≐
      multiplicity d p e*fact N*excess (pw p e) A W V m := by
  intro A W V
  have cover := weight_cap (selected places (partner Q p e τ)) Q x N b (x*b)
    hQ hx hN hb div (le_refl _)
  have small := (place_weight_bounds (selected places τ) Q x N b hQ hx hN hb div).andE₂.andE₂.andE₁
  exact rows_read d p e N (classOneMask q τ) (x*b) W V m hp (Common.eqb_zero_or_one _ _)
    cover (le_trans small (le_trans (le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b hx)) cover))

/-- The actual prime row and the directed coefficient deduction
account for the same height, with the marking saving and the two
corrections retained exactly. -/
theorem site_price (d p e q Q places x N b m τ M M' K K' n B H : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let j := pw p e
    let F := multiplicity d p e*fact N
    let A := classOneMask q τ*(x*b)
    let W := placeWeight (selected places τ) x N b
    let V := placeWeight (selected places (partner Q p e τ)) x N b
    let L := singletons M K n
    let R := singletons M' K' n
    (Γ ⊢[PRAAx] le L A) → (Γ ⊢[PRAAx] lowColumns K' n ≐ V+B) →
    (Γ ⊢[PRAAx] lowBoxes K n ≐ m*W+H) → (Γ ⊢[PRAAx] lowBoxes K' n ≐ m*V+H) →
    (Γ ⊢[PRAAx] j*siteGain d p e q Q places x N b m τ +
      F*(deduction j M M' K K' n + removed A L (j*V)) ≐
      F*(A + lowBoxes K n + lowColumns K n + correction j L R W V m B H)) := by
  intro j F A W V L R kept columns sourceBoxes partnerBoxes
  have budget := deduction_gain_balance j M M' K K' n A W V m B H (pw_one_le hp e)
    kept columns sourceBoxes partnerBoxes
  have gain := site_gain_read d p e q Q places x N b m τ hp hQ hx hN hb div
  ipra_lc [j,F,A,W,V,L,R] natEq gain + 𝔞 F*natEq budget

#print axioms rows_read
#print axioms site_gain_read
#print axioms site_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
