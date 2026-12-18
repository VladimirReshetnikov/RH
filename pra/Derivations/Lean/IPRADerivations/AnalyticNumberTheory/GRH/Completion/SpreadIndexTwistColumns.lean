import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistGain

/-! # The selected graph with prime-dependent stacks

Keep the clearing matrix of the selected rational subspace fixed
throughout the local tests. The two stacks, their auxiliary scalars
and the twist comparisons can change from prime to prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalGraphColumns (divisor subst_divisor)
open TerminalCorrectedGram (Data)
open TerminalGainPrice (at_shift)
open TerminalIndexEffective (allPrimes)
open TerminalIndexSplit (graphPrice scalar)
open TerminalIndexStack (comparisons graphTests)
open TerminalLatticeSample (PlaceProof)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedPair (atInput)

structure Twists where
  gamma : PTm 2
  volume : PTm 2
  degree : PTm 2
  left : PTm 2
  right : PTm 2
  leftAux : PTm 2
  rightAux : PTm 2

namespace Twists

variable {Γ : List (Fm PTm 1)} (b : Twists) (s : SourceData) (P τ h r : PTm 1)
  (a : Data 1) (W L : PTm 1)

def model := twist (atInput a (var 1 : PTm 2)) b.gamma b.volume

def point :=
  let p : PTm 2 := var 0
  let x : PTm 2 := var 1
  let z := b.model a
  z.entryDegree ≐ b.degree+b.degree ⋏
  (nonzero (z.q (Syn.shift r)) ⟶ comparisons z b.degree b.left b.right b.leftAux b.rightAux) ⋏
  graphTests z p (scalar p (-s.rounded.val p x)) (Syn.shift W) (Syn.shift L)
    (Syn.shift r) b.degree b.left b.right b.leftAux b.rightAux

def live (N : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    nonzero (gammaRatio a b.gamma) ⋏ nonzero (volumeRatio a b.volume))

def tests (N : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶ b.point s r a W L)

theorem checks (N : PTm 1) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hk : Γ ⊢[PRAAx] le r a.columnCount)
    (price : Γ ⊢[PRAAx] graphPrice s τ h (divisor W L r) (var 0))
    (nz : Γ ⊢[PRAAx] b.live a N)
    (data : Γ ⊢[PRAAx] b.tests s r a W L N) :
    Γ ⊢[PRAAx] twistChecks s τ h r a b.gamma b.volume N := by
  unfold twistChecks
  ipra_enter [hi,hp] with [hm,hk]
  have f := (data.allOpen.wk.wk.impE hi).impE hp
  dsimp only [point] at f
  ipra_rcases f as ⟨hw,cmp,cols⟩
  have ratios := (nz.allOpen.wk.wk.impE hi).impE hp
  have cost := price.allOpen.wk.wk.impE hp
  rw [show Syn.shift (divisor W L r) = divisor (Syn.shift W) (Syn.shift L) (Syn.shift r)
    by simp only [Syn.shift,subst_divisor]] at cost
  ipra_scope p sh Δ
  have deg : Δ ⊢[PRAAx] le one (b.model a).degree := by
    rw [show (b.model a).degree = Syn.shift a.degree from at_shift _]
    exact hm
  have rank : Δ ⊢[PRAAx] le (Syn.shift r) (b.model a).columnCount := by
    rw [show (b.model a).columnCount = Syn.shift a.columnCount from at_shift _]
    exact hk
  refine .andI ratios.andE₁ (.andI ratios.andE₂ (.impI ?_))
  exact gain_of_mixed (b.model a) _ _ _ _ _ _ _ _ _ _ _ hp.wk deg.wk rank.wk Prf.hyp0
    hw.wk cost.wk (cmp.wk.impE Prf.hyp0) cols.wk

theorem places (B : PTm 2) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hk : Γ ⊢[PRAAx] le r a.columnCount)
    (cap : Γ ⊢[PRAAx] allPrimes s P τ h h)
    (price : Γ ⊢[PRAAx] graphPrice s τ h (divisor W L r) (var 0)) :
    let z := twistInput s P τ h a b.gamma b.volume B
    (Γ ⊢[PRAAx] b.live a ((z.chart r).extent s)) →
    (Γ ⊢[PRAAx] b.tests s r a W L ((z.chart r).extent s)) → PlaceProof Γ s z r := by
  intro z nz t
  exact places_of_twists s P τ h r a b.gamma b.volume B hm cap
    (b.checks s τ h r a W L _ hm hk price nz t)

#print axioms checks
#print axioms places

end Twists
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
