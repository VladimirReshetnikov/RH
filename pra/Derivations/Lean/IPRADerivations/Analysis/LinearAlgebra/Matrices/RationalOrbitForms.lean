import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitDecay
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalResidueForms
import IPRADerivations.Combinatorics.WeightedTests.SpreadMinorMask

/-! # The two moment cases with explicit kernel witnesses

One place outside the current assignment suffices for the open
estimate. At that place compute the mask from the failed leading
blocks and count their kernels with digit pivots and unit shifts. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open RationalNaturalKernel (KernelWitness minors_of_forms)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorUnion (mask mask_covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def screened (T : OrbitTests n) (W : KernelWitness) (length : PTm 2) :=
  let fail := ResiduePivot.bad W.kernel W.readPrime
  { T with kernel := W.kernel, bad := fail, closed := mask fail length }

def formTests (T : OrbitTests n) (W : KernelWitness) (length U inv X : PTm 2)
    (G H A N m s v b y u K x I q f : PTm n) (terminal : Fm PTm n) :=
  (T.screened W length).decayWith U inv X G H A N m s v b y u K x I q f terminal fun i =>
    (inst2 length zero T.testArg ≐ T.minorCount) ⋏
    (inst2 W.readPrime zero T.testArg ≐ T.fieldSize) ⋏
    W.blocks inv T.fixer T.rank T.vectorChild T.dualChild T.pairing T.vector T.dual
      T.lastIndex N T.fieldSize T.minorCount T.dimension u T.fixerArg i T.testArg

theorem decay_of_forms {T : OrbitTests n} {W : KernelWitness} {length U inv X : PTm 2}
    {G H A N m s v b y u K x I q f : PTm n} {terminal : Fm PTm n}
    (hq : Γ ⊢[PRAAx] LeanProofs.IPRA.AnalyticNumberTheory.Primes.prime T.fieldSize)
    (h : Γ ⊢[PRAAx] T.formTests W length U inv X G H A N m s v b y u K x I q f terminal) :
    Γ ⊢[PRAAx] (T.screened W length).decay U inv X G H A N m s v b y u K x I q f terminal := by
  dsimp only [formTests,decayWith,decayCases] at h
  ipra_rcases h as full | ⟨openSum,nonempty,cosets,size,read,blocks⟩ with [hq]
  · exact .orI₁ full
  · exact .orI₂ (.andI openSum (.andI nonempty (.andI cosets
      (.andI (mask_covers (ResiduePivot.bad W.kernel W.readPrime) N size) (minors_of_forms hq read blocks)))))

#print axioms decay_of_forms

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
