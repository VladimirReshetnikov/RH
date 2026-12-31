import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelIdealTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelPairAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLiftAnnihilation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnVanishingMotion

/-! # The regular kernel from two primary tensor seeds

The rank parameters determine both seed matrices. Lift each to the
product with an identity in the other factor. The resulting regular
kernel depends only on the two primes, dimension and number of slots. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total args permutation)
open RationalIndependentColumns (complement subst_complement idempotent subst_idempotent)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalMatrixAverages (difference delta)
open RationalMatrixFamilies (rowBody)
open RationalProjectedEnergy (ProjectionData)
open RationalProjectedEnergy.Regular (convolution convolutionData subst_convolutionData ideal
  subst_ideal central centralKernel subst_centralKernel liftLeft liftRight subst_liftLeft
  subst_liftRight tensorSeeds subst_tensorSeeds)
open RationalTranslatedRank (part subst_part)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p : PTm n}

def primarySeed (q d f : PTm n) :=
  let P := part (tuplePacket degreeCode lowerCode) q d one (tupleData q d (canonicalData q d))
  tensorSeeds q d f (identityMat (Tuple.total q d one)) P

ipra_subst primarySeed [subst_tensorSeeds,subst_identityMat,Tuple.subst_total,subst_part,
  subst_tupleData,subst_canonicalData]

def primaryLeft (q p d f : PTm n) :=
  liftLeft q p d f (primarySeed q d f) (Tuple.total q d f)

def primaryRight (q p d f : PTm n) :=
  liftRight q p d f (primarySeed p d f) (Tuple.total p d f)

def primaryWidth (q p d f : PTm n) := Tuple.total q d f * Tuple.total p d f

ipra_subst primaryLeft [subst_liftLeft,subst_primarySeed,Tuple.subst_total]
ipra_subst primaryRight [subst_liftRight,subst_primarySeed,Tuple.subst_total]
ipra_subst primaryWidth [Tuple.subst_total]

def primaryCoefficient : PTm 2 :=
  let keep := difference delta rowBody
  convolution (permutation true) keep keep

def primaryArgument (q p d f : PTm n) :=
  let N := total q p d f
  let u := args q p d f
  let z := fun W => pairT (complement (ideal W N (primaryWidth q p d f) u) N) zero
  convolutionData N u (z (primaryLeft q p d f)) (z (primaryRight q p d f))

ipra_subst primaryArgument [subst_convolutionData,Simultaneous.subst_total,Simultaneous.subst_args,
  subst_complement,subst_pairT,subst_ideal,subst_primaryWidth,subst_primaryLeft,subst_primaryRight]

def primaryKernel (q p d f : PTm n) :=
  centralKernel primaryCoefficient (total q p d f) (args q p d f) (primaryArgument q p d f)

ipra_subst primaryKernel [subst_centralKernel,Simultaneous.subst_total,Simultaneous.subst_args,
  subst_primaryArgument]

theorem primary_kernel (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    Γ ⊢[PRAAx] central primaryCoefficient N (args q p d f) (primaryArgument q p d f) ⋏
      idempotent (primaryKernel q p d f) N := by
  intro N
  -- The seed construction overwrites the coefficient and its parameter.
  let D : ProjectionData n := by constructor <;> exact zero
  let W := primaryLeft q p d f
  let Y := primaryRight q p d f
  let r := primaryWidth q p d f
  refine .andI (D.fromSeeds_pair_central D W r Y r d f hq hp) ?_
  have h : Γ ⊢[PRAAx] idempotent (primaryKernel q p d f) (one*N) :=
    D.fromSeeds_product_idempotent D W r Y r d f hq hp
  ipra_rw [one_mul N] at h using [subst_idempotent]
  exact h

#print axioms subst_primaryArgument
#print axioms subst_primaryKernel
#print axioms primary_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
