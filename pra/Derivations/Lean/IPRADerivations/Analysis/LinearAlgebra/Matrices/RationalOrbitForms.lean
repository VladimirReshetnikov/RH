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
open RationalNaturalKernel (KernelWitness minors_of_forms)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorUnion (mask mask_covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def screened (T : OrbitTests n) (length : PTm 2) :=
  { T with closed := mask T.bad length }

def formTests (T : OrbitTests n) (W : KernelWitness) (length U inv X : PTm 2)
    (G H A N m s v b y u K x I q f : PTm n) (terminal : Fm PTm n) :=
  (T.screened length).decayWith U inv X G H A N m s v b y u K x I q f terminal fun i =>
    (inst2 length zero T.testArg ≐ T.minorCount) ⋏
    W.blocks inv T.fixer T.rank T.vectorChild T.dualChild T.pairing T.vector T.dual
      T.kernel T.bad T.lastIndex N T.fieldSize T.minorCount T.dimension u T.fixerArg i T.testArg

theorem decay_of_forms {T : OrbitTests n} {W : KernelWitness} {length U inv X : PTm 2}
    {G H A N m s v b y u K x I q f : PTm n} {terminal : Fm PTm n}
    (hq : Γ ⊢[PRAAx] le one T.fieldSize)
    (h : Γ ⊢[PRAAx] T.formTests W length U inv X G H A N m s v b y u K x I q f terminal) :
    Γ ⊢[PRAAx] (T.screened length).decay U inv X G H A N m s v b y u K x I q f terminal := by
  dsimp only [formTests,decayWith] at h
  ipra_rcases h as full | ⟨openSum,nonempty,cosets,size,blocks⟩ with [hq]
  · exact .orI₁ full
  · exact .orI₂ (.andI openSum (.andI nonempty (.andI cosets
      (.andI (mask_covers T.bad N size) (minors_of_forms hq blocks)))))

#print axioms decay_of_forms

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
