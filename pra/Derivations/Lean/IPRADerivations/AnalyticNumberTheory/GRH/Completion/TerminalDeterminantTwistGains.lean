import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantInactiveTwist

/-! # Pay the prime costs with the unpowered local Gram determinants

The two local changes of metric cancel in the combined row. The graph
index can therefore be paid before raising the norm to the common
power. Away from the chosen primes, retain the credit at the level. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open TerminalCorrectedGram (Data)
open TerminalIndexEffective (request)
open TerminalIndexNorm (twist twistInput gammaRatio volumeRatio combined_twist_value gain)
open TerminalIndexTable (row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (smallNonsplit)
open TerminalStandardTail (valid)

variable {M : PRAModel} {x : M.V} (s : SourceData) (P τ h r : PTm 1)
  (a : Data 1) (g v B : PTm 2) (N : PTm 1)

def levelThreshold (p : PTm 1) :=
  -ZT.ofNat (eqb p s.exceptionPrime*(two*s.lifts*s.placeCount*s.base))

/-- The two thresholds depend on the source and its budget. The same
choice applies to a norm bound or to a sufficient test on columns. -/
def atThresholds (Q h' k p : PTm 1) (C : ZB) (Ω : Set (Fm PTm 1))
    (test : ZT 1 → Prop) :=
  ((smallNonsplit s.twist p s.far ≐ one) ∈ Ω → test (stackThreshold s p)) ∧
  ((smallNonsplit s.twist p s.far ≐ zero) ∈ Ω →
    (dvd p (denominatorOf Q) ∈ Ω ∨ zle (ZT.ofNat zero)
      (C.val p (var 0) + ZT.ofNat (stackLevelCredit s h' k p)) ∉ Ω) →
    test (levelThreshold s p))

theorem atThresholds.mono {z : SourceData} {Q h' k p : PTm 1} {C : ZB}
    {Ω : Set (Fm PTm 1)} {f g' : ZT 1 → Prop}
    (tests : atThresholds z Q h' k p C Ω f) (step : ∀ u, f u → g' u) :
    atThresholds z Q h' k p C Ω g' :=
  ⟨fun on => step _ (tests.1 on),fun off bad => step _ (tests.2 off bad)⟩

/-- Only one local norm, before taking powers, is tested at a prime.
At inactive primes the test is needed only in the two cases where
denominator integrality and a nonnegative charge do not suffice. -/
def twistGains (Ω : Set (Fm PTm 1)) :=
  let Q := scalarPower (a.q r) P
  let C := ((twistInput s P τ h a g v B).chart r).combined
  ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
    let b := twist a (inst2 g p (var 0)) (inst2 v p (var 0))
    let test := gain b p r (request s one τ h p (var 0))
    nonzero (b.q r) ∈ Ω →
    atThresholds s Q (a.degree*P) r p C Ω (fun u => test u ∈ Ω)

private theorem active_gain {Γ : List (Fm PTm 1)} (d c R : PTm 1) (u X Y Z : ZT 1)
    (read : Γ ⊢[PRAAx] ZT.eq (X+Y) (ZT.ofNat (two*d*R)+ZT.ofNat P*Z))
    (room : Γ ⊢[PRAAx] le (P*c) R)
    (paid : Γ ⊢[PRAAx] zle (-Z) (ZT.ofNat d*(ZT.ofNat (two*c)-ZT.ofNat (two*r)*u))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat two*(ZT.ofNat (d*P*r)*u)-X) Y := by
  ipra_zle 𝔞 P*zsl paid + 𝔞 (two*d)*sl room with ZT.toZ_eq read

private theorem inactive_gain {Γ : List (Fm PTm 1)} (d c R p : PTm 1) (Z : ZT 1)
    (room : Γ ⊢[PRAAx] le (P*c) R)
    (paid : Γ ⊢[PRAAx] zle (-Z)
      (ZT.ofNat d*(ZT.ofNat (two*c)-ZT.ofNat (two*r)*levelThreshold s p))) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat P*Z))
      (ZT.ofNat (two*d*R)+ZT.ofNat (stackLevelCredit s (d*P) r p)) := by
  ipra_zle [levelThreshold,stackLevelCredit] 𝔞 P*zsl paid + 𝔞 (two*d)*sl room

theorem local_stacks_of_twist_gains
    (hm : le one a.degree ∈ theory M x) (hn : nonzero (a.q r) ∈ theory M x)
    (ok : valid s (var 0) ∈ theory M x) (hl : le one s.lifts ∈ theory M x)
    (cap : ∀ p : PTm 1, prime p ∈ theory M x →
      le (P*request s one τ h p (var 0)) (row s P (τ*h) p (var 0)) ∈ theory M x)
    (live : Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      nonzero (gammaRatio a g) ⋏ nonzero (volumeRatio a v)) ∈ theory M x)
    (tests : twistGains s P τ h r a g v B N (theory M x)) :
    let Q := scalarPower (a.q r) P
    let C := ((twistInput s P τ h a g v B).chart r).combined
    localStacks s Q (a.degree*P) r N (combinedRow s (a.degree*P) r C) (theory M x) := by
  intro Q C
  refine local_stacks_of_combined s Q (a.degree*P) r N C ok hl ?_
    (inactive_of_twist s P τ h r a g v B N hm hn live ?_)
  · intro p hi hp on
    have ratios := twist_ratios_at a g v N p live hi hp
    obtain ⟨nz,read⟩ := mem_and_iff.mp (ipra_fact [hp,hm,hn,ratios] =>
      combined_twist_value s P τ h r a g v B p hp hm hn ratios.andE₁ ratios.andE₂)
    ipra_derive [read,room := cap p hp,paid := (tests p hi hp nz).1 on]
    exact active_gain P r a.degree _ _ _ _ _ _ read room paid
  · intro p hi hp off K y bad nz
    ipra_derive [room := cap p hp,paid := (tests p hi hp nz).2 off bad]
    exact inactive_gain s P r a.degree _ _ p (RationalPrimeValuation.value p y) room paid

#print axioms local_stacks_of_twist_gains

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
