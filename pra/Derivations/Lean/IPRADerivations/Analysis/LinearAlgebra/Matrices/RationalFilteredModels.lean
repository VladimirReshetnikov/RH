import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledModels
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledMass

/-! # Sample tests obtained from separate filters and one error estimate -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalMatrixAverages (defectBody defectData)
open RationalMetricTraceInequalities (rectMetricAdjoint)
open Regular (axisMass filteredRows sampled_mass)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side : Bool} {U K rev : PTm 2}
variable {q p d f G H A m s b x u v : PTm n}

def filtered (D : ProjectionData n) (K : PTm 2) (q p d f u v : PTm n) : ProjectionData n :=
  { D with
    locate := Samples.locate K
    decode := Samples.decode K
    subgroupSize := Samples.length K q p d f u v
    indexArg := Samples.data q p d f u v }

def levelEstimate (D : ProjectionData n) (active : Bool) (U K : PTm 2)
    (q p d f G H A m s b x z : PTm n) :=
  let e := defectData (rectMetricAdjoint G H A m s) A s m x D.modelArg
  let J := Samples.size K (factorModulus active q p) d f z
  rationalLE (multiply (natCode (pw b (num 12))) (axisMass active (defectBody U D.model) q p d f H s e))
    (natCode (J*s))

theorem filteredTests (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ku : Γ ⊢[PRAAx] neg (inst2 K zero u ≐ zero)) (kv : Γ ⊢[PRAAx] neg (inst2 K zero v ≐ zero))
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (h : Γ ⊢[PRAAx] filteredRows side U D.model K q p d f G H A m s x D.modelArg u v)
    (bound : Γ ⊢[PRAAx] D.levelEstimate (!side) U K q p d f G H A m s b x (factorModulus (!side) u v)) :
    Γ ⊢[PRAAx] (D.filtered K q p d f u v).sampleTests side U (sgB K) G H A m s b
      (total q p d f) (args q p d f) x (factorModulus side u v) := by
  have right := Samples.size_pos d f hp kv
  exact .andI (Common.one_le_mul _ _ (Samples.size_pos d f hq ku) right)
    (.andI (Samples.embedding u hq hp right) (.andI h (sampled_mass hq hp ku kv act h bound)))

#print axioms filteredTests

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
