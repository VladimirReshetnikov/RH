import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDirectProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotLimit

/-! Spend the two index charges on the Gram matrix and use the actual
basis reached by column descent to pay every local column cost. -/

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
open TerminalLatticeSpan (scaled single representation extend nonsingular monic gainPos gainNeg gain_at)
open TerminalLatticeSlope (test)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)
open TerminalEffectiveColumns (columns)
open RationalMatrixProductDeterminant (product)
open TerminalLocalProfile (operator)
open TerminalLatticeSpan (coords)
open TerminalLatticeDescent (run settled)
variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

theorem settled_columns (u : PTm 1) (g v : PTm 2) (p x A m J : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    let c := directCost s τ h r p x
    let X := dilate c A m
    let B := run p X m J
    (Γ ⊢[PRAAx] settled p X m J) →
    (Γ ⊢[PRAAx] columns s P τ h r u (ZB.ofNat g) (ZB.ofNat v) p x B
      (product (operator A m (scalarAt P x)) B m) m) := by
  intro c X B rel
  let d := ratio p (directNeg s r p x) (directPos s τ h r p x)
  let T := coords B (product X B m) m
  have inv : Γ ⊢[PRAAx] multiply c d ≐ scalarOne :=
    (multiply_congr (direct_ratio s τ h r p x hp) (.eqRefl d)).eqTrans (reciprocal _ _ _ hp)
  have nz := rel.andE₁
  have carry := TerminalLatticeDescent.stable p X B m hp nz rel.andE₂
  have q := gain_of_inside p c d (lift A m) B T m hp inv
    (TerminalLatticeMap.change_action (TerminalIndexedMatrix.symm (dilate_lift c A m)) carry)
  have fee := paired_funded s P τ h r u (ZB.ofNat g) (ZB.ofNat v) p x m hp
    (both_fees s P τ h u g v p x m)
  exact TerminalWeightedPaid.paid s P τ h r u (ZB.ofNat g) (ZB.ofNat v) p x c A B
    (dilate d T m) m hp nz fee.andE₁ q.andE₁ q.andE₂ fee.andE₂

#print axioms settled_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
