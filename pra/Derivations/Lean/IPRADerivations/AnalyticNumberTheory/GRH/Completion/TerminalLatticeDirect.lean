import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeLowest

/-! Apply both index losses to the corrected Gram action itself.
A single integral monic relation gives the needed local lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (ratio)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalIndexEffective (request)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (lift)
open TerminalLatticeSpan (scaled single representation monic gainPos gainNeg gain_at)
open TerminalLatticeSlope (test)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)
open TerminalEffectiveColumns (columns)
open RationalMatrixProductDeterminant (product)
open TerminalLocalProfile (operator)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

def directCost (p x : PTm n) :=
  pairedCost p (scalarAt r x) (request s one τ h p x) (s.rounded.val p x)

def directPos (p x : PTm n) :=
  let t := request s one τ h p x
  gainPos s r p x + t + t

def directNeg (p x : PTm n) := gainNeg s r p x + zero + zero

theorem direct_ratio (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] directCost s τ h r p x ≐ ratio p (directPos s τ h r p x) (directNeg s r p x) := by
  let d := ratio p (request s one τ h p x) zero
  have e := (multiply_congr (gain_at s r p x hp) (.eqRefl d)).eqTrans
    (TerminalIndexedRatio.add _ _ _ _ _ hp)
  exact (multiply_congr e (.eqRefl d)).eqTrans (TerminalIndexedRatio.add _ _ _ _ _ hp)

def directBasis (p x A m : PTm n) :=
  single p (dilate (directCost s τ h r p x) A m) m

theorem direct_columns (u : PTm 1) (g v : PTm 2) (p x A m J : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    let c := directCost s τ h r p x
    let X := dilate c A m
    let B := single p X m
    (Γ ⊢[PRAAx] monic p X (unit m) m J) →
    (Γ ⊢[PRAAx] columns s P τ h r u (ZB.ofNat g) (ZB.ofNat v) p x B
      (product (operator A m (scalarAt P x)) B m) m) := by
  intro c X B rel
  let d := ratio p (directNeg s r p x) (directPos s τ h r p x)
  let T := representation p X (unit m) m J
  have inv : Γ ⊢[PRAAx] multiply c d ≐ scalarOne :=
    (multiply_congr (direct_ratio s τ h r p x hp) (.eqRefl d)).eqTrans (reciprocal _ _ _ hp)
  have hn := (TerminalStandardPower.basis p m hp).andE₁
  have nz := TerminalLatticeSpan.nonsingular p X (unit m) m hp hn
  have carry := TerminalLatticeSpan.extend p X (unit m) m J hp hn rel.andE₁ rel.andE₂
  have q := gain_of_inside p c d (lift A m) B T m hp inv
    (TerminalLatticeMap.change_action (TerminalIndexedMatrix.symm (dilate_lift c A m)) carry)
  have fee := paired_funded s P τ h r u (ZB.ofNat g) (ZB.ofNat v) p x m hp
    (both_fees s P τ h u g v p x m)
  exact TerminalWeightedPaid.paid s P τ h r u (ZB.ofNat g) (ZB.ofNat v) p x c A B
    (dilate d T m) m hp nz fee.andE₁ q.andE₁ q.andE₂ fee.andE₂

#print axioms direct_ratio
#print axioms direct_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
