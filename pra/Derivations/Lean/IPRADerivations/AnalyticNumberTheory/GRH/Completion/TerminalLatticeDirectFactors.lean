import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDirectProgram

/-! Apply the lowest valuation criterion to a single fixed corrected
element. Only the factor data may vary with the prime. No list
of common changes of basis enters the test. -/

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
open TerminalIndexedRelation (relation)
open TerminalLatticeSlope (lowest of_lowest_factor)
open TerminalNewtonFactors (Table)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

variable (a : Data 1) (g v : PTm 2) (R : Table) (V : ZB) (C L : PTm 1)

def fixedRelation (x : PTm n) :=
  let b := atInput a x
  relation two b.F (b.H (scalarAt r x)) b.degree one zero zero zero (scalarAt C x)

def directFactors (N x : PTm n) :=
  let z := Syn.shift x
  let m := scalarAt a.degree z
  let b := scalarAt C z
  let w := scalarAt L z
  let y := pairT (var 0) z
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      (var 0) z (scalarAt (a.A r) z) m) ⟶
    fixedRelation r a C z ⋏ R.data V m y ⋏ R.aligned b (var 0) w m y ⋏
      lowest V w m y (directPos s τ h r (var 0) z) (directNeg s r (var 0) z))

theorem all_from_lowest (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] directFactors s P τ h r a g v R V C L N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (a.A r) a.degree
      (directChoice s P τ h r a g v) N x := by
  refine TerminalStandardBasis.reduce _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  dsimp only [exceptions]
  ipra_enter [hi,hp,bad] with [hm] using [subst_scalarAt]
  rw [directProgram_at]
  ipra_scope p sh Δ shifting [x]
  ipra_rcases ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad as ⟨rel,d,aligned,bound⟩
  exact direct_local s P τ h r g v a p x' (scalarAt C x') hp hm
    (.andI rel (of_lowest_factor R V _ _ _ _ _ _ _ d aligned bound))

#print axioms all_from_lowest

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
