import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameCentral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFramePrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalTests

/-! Supply a split level by its generators. The
orthogonal projector, central coefficients and first entry
test are derived from the orbit and its dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open SpreadDualVolume (dimension)
open SpreadClassPairing (character)
open SpreadLevelScale (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem level_of_generators (T Z : PTm 2) (p r k s A m b d : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    let N := dimension r k
    let G := survivors p N s
    let u := normalizedInput p r k s
    let K := coefficient b
    let P := RegularFrame.ideal p N s A m
    let y := pairT d (input p N s u)
    (Γ ⊢[PRAAx] le (K*K*RegularFrame.size p N s A m) (G*two)) →
    (Γ ⊢[PRAAx] Phase.tableLaw Z p y) →
    (Γ ⊢[PRAAx] Dilation.raw (character T) Z p r k s y) →
    (Γ ⊢[PRAAx] (splitLevel T p N s P u).tests b d) := by
  intro N G u K P y cap law h
  have f : Γ ⊢[PRAAx] field p N :=
    .andI prime.andE₁ (.andI (by ipra_le! using [N,dimension]) prime)
  exact level_of_trace T Z p r k s P b d prime hs (RegularFrame.ideal_projection p N s A m)
    (RegularFrame.central _ _ _ _ _ _ _ _ f) (RegularFrame.price _ _ _ _ _ _ f cap) law h

#print axioms level_of_generators

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
