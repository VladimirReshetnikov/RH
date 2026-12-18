import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftSupport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledDefect

/-! # Model and reference tests from translated rows

Choose the subgroup by an embedding into the simultaneous ranks,
and cut the defect down to the fibers meeting the subgroup. Compute
the model for the trace test separately by setting it to zero off
the support of the coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total args permutation factor)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalMatrixAverages (defectBody)
open RationalMatrixFamilies (mass supportedOn)
open RationalSignedPairing (moved)
open Regular (cut sampledData sampleRows sample_reference sample_equivariant liftLeft liftRight)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side : Bool}
variable {U test rev : PTm 2} {q p d f G H A s m b x z : PTm n}

def sampled (D : ProjectionData n) (side : Bool) (U test : PTm 2) (G H A m s x u z : PTm n) :
    ProjectionData n :=
  { D with
    shift := permutation false, shiftInv := permutation true, shiftArg := u
    unitary := moved D.locate D.model, unitaryArg := pairT D.indexArg D.modelArg
    error := cut side test (defectBody U D.model)
    errorArg := sampledData G H A m s x D.modelArg u z }

def sampleTests (D : ProjectionData n) (side : Bool) (U test : PTm 2) (G H A m s b N u x z : PTm n) :=
  let K := D.sampled side U test G H A m s x u z
  let J := D.subgroupSize
  le one J ⋏ embeds D.locate D.decode J N D.indexArg ⋏
    sampleRows side U D.model D.locate test G H A m s J N x D.modelArg u D.indexArg z ⋏
    rationalLE (multiply (natCode (pw b (num 12))) (mass K.error H H s N K.errorArg)) (natCode (J*s))

theorem errorTests_of_sample (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (support : Γ ⊢[PRAAx] supportedOn D.coeff (factor side) (total q p d f) D.coeffArg
      (args q p d f) zero)
    (src : Γ ⊢[PRAAx] D.sampleTests side U test G H A m s b (total q p d f) (args q p d f) x z) :
    let N := total q p d f
    let u := args q p d f
    let K := D.sampled side U test G H A m s x u z
    Γ ⊢[PRAAx] K.errorTests U G H A m s b N u x ⋏ K.reference U G H A m s x := by
  unfold sampleTests at src
  ipra_rcases src as ⟨pos,idx,rows,h⟩
  exact .andI (.andI pos (.andI idx (.andI (sample_equivariant hq hp act support idx rows) h)))
    (sample_reference rows)

def sampledModel (D : ProjectionData n) (side : Bool) (U test : PTm 2)
    (W r G H A m s N u x z : PTm n) : ProjectionData n :=
  let K := (D.fromSeeds W r N u).sampled side U test G H A m s x u z
  (K.onFiber (factor side) u zero s).withConjugation N u

theorem modelTests_of_sample (D : ProjectionData n) (W r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (support : let N := total q p d f
      let u := args q p d f
      let K := D.fromSeeds W r N u
      Γ ⊢[PRAAx] supportedOn K.coeff (factor side) N K.coeffArg u zero)
    (chars : Γ ⊢[PRAAx] (D.onFiber (factor side) (args q p d f) zero s).characterTest s
      (total q p d f) (args q p d f))
    (src : Γ ⊢[PRAAx] D.sampleTests side U test G H A m s b (total q p d f) (args q p d f) x z) :
    let N := total q p d f
    let u := args q p d f
    let K := D.sampledModel side U test W r G H A m s N u x z
    Γ ⊢[PRAAx] K.modelTests U G H A m s b N u x ⋏ K.reference U G H A m s x := by
  intro N u K
  have h := (D.fromSeeds W r N u).errorTests_of_sample hq hp act support src
  exact .andI ((D.sampled side U test G H A m s x u z).fromSeeds_modelTests_onFiber
    W r (factor side) u zero hq hp support chars h.andE₁) h.andE₂

theorem sample_left (D : ProjectionData n) (W k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (chars : Γ ⊢[PRAAx] (D.onFiber (factor true) (args q p d f) zero s).characterTest s
      (total q p d f) (args q p d f))
    (src : Γ ⊢[PRAAx] D.sampleTests true U test G H A m s b (total q p d f) (args q p d f) x z) :
    let N := total q p d f
    let u := args q p d f
    let K := D.sampledModel true U test (liftLeft q p d f W k) (k*Tuple.total p d f) G H A m s N u x z
    Γ ⊢[PRAAx] K.modelTests U G H A m s b N u x ⋏ K.reference U G H A m s x :=
  D.modelTests_of_sample _ _ hq hp act (D.support_left W k d f hq hp) chars src

theorem sample_right (D : ProjectionData n) (W k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (chars : Γ ⊢[PRAAx] (D.onFiber (factor false) (args q p d f) zero s).characterTest s
      (total q p d f) (args q p d f))
    (src : Γ ⊢[PRAAx] D.sampleTests false U test G H A m s b (total q p d f) (args q p d f) x z) :
    let N := total q p d f
    let u := args q p d f
    let K := D.sampledModel false U test (liftRight q p d f W k) (Tuple.total q d f*k) G H A m s N u x z
    Γ ⊢[PRAAx] K.modelTests U G H A m s b N u x ⋏ K.reference U G H A m s x :=
  D.modelTests_of_sample _ _ hq hp act (D.support_right W k d f hq hp) chars src

#print axioms errorTests_of_sample
#print axioms modelTests_of_sample
#print axioms sample_left
#print axioms sample_right

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
