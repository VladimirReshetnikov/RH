import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDirectFactors

/-! A version with no external recurrence or valuation table.
The only local inequality is at the computed worst slope of the
actual corrected element. -/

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
open TerminalStandardBasis (simple exceptions)
open TerminalLatticeSpan (recurrence)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

variable (a : Data 1) (g v : PTm 2)

def computedNeeded (N x : PTm n) :=
  let z := Syn.shift x
  let b := atInput a z
  let C := recurrence b.F (b.H (scalarAt r z)) b.degree
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    test (var 0) (directPos s τ h r (var 0) z) (directNeg s r (var 0) z) C b.degree)

theorem all_from_computed (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] computedNeeded s P τ h r a g v N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      (a.A r) a.degree (directChoice s P τ h r a g v) N x := by
  refine TerminalStandardBasis.reduce _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  dsimp only [exceptions]
  ipra_enter [hi,hp,bad] with [hm] using [subst_scalarAt]
  rw [directProgram_at]
  ipra_scope p sh Δ shifting [x]
  let b := atInput a x'
  let D := b.H (scalarAt r x')
  have t := ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  refine direct_local s P τ h r g v a p x' (recurrence b.F D b.degree) hp hm (.andI ?_ t)
  exact TerminalIndexedSolver.solve two b.F D b.degree one zero zero PhiLower.prime_two
    (sequence_length _ _ _) (b.input_at (scalarAt r x') hm).andE₂.andE₁

#print axioms all_from_computed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
