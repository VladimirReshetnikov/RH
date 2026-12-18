import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularInvariance
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeedProjection
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankConjugationMean

/-! # Model tests for full conjugation at simultaneous ranks

The character test is an unnormalized sum over pairs of ranks.
For a projector computed from seeds, the only other model tests
concern the subgroup and its error family. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args total_pos conjugation undoConjugation mean_bound)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalMatrixAverages (defectBody defectData)
open RationalMatrixFamilies (mass equivariant)
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalSignedPairing (canonicalValues canonical_complement correlations)
open Regular (central centralKernel central_invariant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H A m s b x q p d f : PTm n} {U : PTm 2}

def withConjugation (D : ProjectionData n) (N u : PTm n) : ProjectionData n :=
  { D with conj := conjugation, conjInv := undoConjugation, meanSize := N, conjArg := u }

def characterTest (D : ProjectionData n) (s N u : PTm n) :=
  rationalLE (correlations conjugation (character D.model) N N u (pairT D.modelArg s))
    (natCode (N*(two*(s*s))))

def errorTests (D : ProjectionData n) (U : PTm 2) (G H A m s b N u x : PTm n) :=
  let M := centralKernel D.coeff N u D.coeffArg
  let J := D.subgroupSize
  le one J ⋏ embeds D.locate D.decode J N D.indexArg ⋏
  equivariant D.error (defectBody U D.model) D.coeff D.shift D.shiftInv D.unitary D.locate M H s N J
    D.errorArg (defectData (rectMetricAdjoint G H A m s) A s m x D.modelArg) D.coeffArg
    D.shiftArg D.unitaryArg D.indexArg ⋏
  rationalLE (multiply (natCode (pw b (num 12))) (mass D.error H H s N D.errorArg)) (natCode (J*s))

def conjugationTests (D : ProjectionData n) (U : PTm 2) (G H A m s b N u x : PTm n) :=
  D.characterTest s N u ⋏ D.errorTests U G H A m s b N u x

theorem modelTests_of_conjugation (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central D.coeff (total q p d f) (args q p d f) D.coeffArg)
    (can : Γ ⊢[PRAAx] canonicalValues D.coeff (total q p d f) D.coeffArg)
    (src : Γ ⊢[PRAAx] D.conjugationTests U G H A m s b (total q p d f) (args q p d f) x) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] (D.withConjugation N u).modelTests U G H A m s b N u x :=
  .andI (total_pos d f hq hp) (.andI (central_invariant hq hp hc can)
    (.andI (mean_bound hq hp src.andE₁) src.andE₂))

theorem fromSeeds_modelTests (D : ProjectionData n) (W r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (src : Γ ⊢[PRAAx] (D.fromSeeds W r (total q p d f) (args q p d f)).conjugationTests
      U G H A m s b (total q p d f) (args q p d f) x) :
    let N := total q p d f
    let u := args q p d f
    let K := (D.fromSeeds W r N u).withConjugation N u
    Γ ⊢[PRAAx] K.modelTests U G H A m s b N u x :=
  modelTests_of_conjugation _ hq hp (D.fromSeeds_central W r d f hq hp)
    (canonical_complement _ (total_pos d f hq hp)) src

#print axioms modelTests_of_conjugation
#print axioms fromSeeds_modelTests

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
