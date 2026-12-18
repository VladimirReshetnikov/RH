import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProductComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeProductClock

/-! # Four height bounds for the volume product

Use the comparison determinant at the trivial twist, the finite
comparison denominators and the ramified and main Hecke products.
Each bound is for an aggregate rational quotient. There is only one
cross multiplication relating their product to the selected volume.

The first price pays for the two units of slack in the transfer, one
per column after dividing by the clearing factor and one before that
division. All other prices agree with the single-lift bound before
weakening it to a multiple of the logarithm of the base. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under product)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (volumeExponent productQuote quote_of_majorant majorant)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)

variable {Γ : List (Fm PTm 1)}

structure LiftProducts where
  trivialNum : PTm 1
  trivialDen : PTm 1
  finiteNum : PTm 1
  finiteDen : PTm 1
  ramifiedNum : PTm 1
  ramifiedDen : PTm 1
  mainNum : PTm 1
  mainDen : PTm 1

namespace LiftProducts

variable (a : LiftProducts)

def covers (e : ZT 2) (N : PTm 1) :=
  majorant e N (a.trivialNum*a.finiteNum*(a.ramifiedNum*a.mainNum))
    (a.trivialDen*a.finiteDen*(a.ramifiedDen*a.mainDen))

def heights (c v T f m b X r k β Δ : PTm 1) :=
  let d := c*v*m
  under a.trivialNum a.trivialDen T
    (ZT.ofNat (d*(num 3*arch T f m b))-ZT.ofNat (c*v*T+T)) ⋏
  under a.finiteNum a.finiteDen T (ZT.ofNat (d*(r*β))) ⋏
  under a.ramifiedNum a.ramifiedDen T (ZT.ofNat (d*(num 10*m*X*T))) ⋏
  under a.mainNum a.mainDen T (ZT.ofNat (d*k)*(ZT.ofNat (num 6*β)-ZT.ofNat Δ))

theorem quote {e : ZT 2} {N c v T f m b X r k β Δ : PTm 1}
    (ht : Γ ⊢[PRAAx] le one T) (h : Γ ⊢[PRAAx] a.covers e N)
    (prices : Γ ⊢[PRAAx] a.heights c v T f m b X r k β Δ) :
    let l := lift T f m b X r k β Δ
    Γ ⊢[PRAAx] productQuote e N T c (ZT.ofNat v*(ZT.ofNat m*l-ZT.ofNat T)) := by
  have cmp := product ht prices.andE₁ prices.andE₂.andE₁
  have hecke := product ht prices.andE₂.andE₂.andE₁ prices.andE₂.andE₂.andE₂
  exact quote_of_majorant ht h (product ht cmp hecke) (by unfold lift; ipra_zle 0)

def tests (s : Inputs) (t B D v : PTm 1) (z : Chart) (M L : PTm 1)
    (V : PTm 2) (q p n : PTm 1) :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let K := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact o.far*E*fact L
  let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
  let Δ := amount s x t B D M L
  let N := z.extent o
  let e := volumeExponent V q p n v o.lifts z.degree N
  a.covers e N ⋏ a.heights z.clearing v T o.placeCount o.lifts o.base o.far
    (auxiliaryRank x) o.rank β Δ

theorem clock {s : Inputs} {t B D v M L q p n : PTm 1} {z : Chart} {V : PTm 2}
    (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus cutoffCoordinate))
    (h : Γ ⊢[PRAAx] a.tests s t B D v z M L V q p n) :
    Γ ⊢[PRAAx] productClock s t B D v z M L V q p n :=
  a.quote (Common.one_le_mul _ _ (Common.one_le_mul _ _ (factorial_positive _)
    (Common.one_le_mul _ _ Common.one_le_two hf)) (factorial_positive L)) h.andE₁ h.andE₂

#print axioms quote
#print axioms clock

end LiftProducts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs
