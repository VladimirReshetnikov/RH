import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLiftAnnihilation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSeedAnnihilation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelIdealTest

/-! # The complementary tensor test on a product of regular kernels

Keep tensors with a marked factor at each prime. The tensor product
of the complementary projectors at either prime kills every kept
column, even after extension to the full two-sided ideal. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total args)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (idempotent complement subst_complement)
open RationalMatrixAlgebra (identityMat matEq matMul)
open RationalMatrixTraceAndProjectors (idempotent_complement)
open RationalTensorPower (stable stable_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d C E : PTm n}

def complementTest (p d f C : PTm n) :=
  tensorTest p d f (complement C (Tuple.total p d one))

ipra_subst complementTest [subst_tensorTest,subst_complement,Tuple.subst_total]

theorem complement_tensor (f : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (idem : Γ ⊢[PRAAx] idempotent C (Tuple.total p d one)) :
    let A := Tuple.total p d f
    let W := tensorSeeds p d f (identityMat (Tuple.total p d one)) C
    Γ ⊢[PRAAx] matEq (matMul (complementTest p d f C) W A A A) (zeroMat A A) A A :=
  annihilate_tensorSeeds (d := d) (identityMat (Tuple.total p d one)) f hp
    (idempotent_complement idem).andE₂.andE₂

theorem complement_product (D J : ProjectionData n) (f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hC : Γ ⊢[PRAAx] stable C q d one) (hE : Γ ⊢[PRAAx] stable E p d one)
    (ic : Γ ⊢[PRAAx] idempotent C (Tuple.total q d one))
    (ie : Γ ⊢[PRAAx] idempotent E (Tuple.total p d one)) :
    let A := Tuple.total q d f
    let B := Tuple.total p d f
    let N := total q p d f
    let u := args q p d f
    let W := tensorSeeds q d f (identityMat (Tuple.total q d one)) C
    let Y := tensorSeeds p d f (identityMat (Tuple.total p d one)) E
    let K := D.fromSeeds (liftLeft q p d f W A) (A*B) N u
    let L := J.fromSeeds (liftRight q p d f Y B) (A*B) N u
    let P := K.regularProduct L N u
    let S := liftLeftTest q p d f (complementTest q d f C)
    let T := liftRightTest q p d f (complementTest p d f E)
    Γ ⊢[PRAAx] matEq (matMul S P N N N) (zeroMat N N) N N ⋏
      matEq (matMul T P N N N) (zeroMat N N) N N := by
  have l := stable_tensorSeeds f hq (stable_id hq d one) hC
  have r := stable_tensorSeeds f hp (stable_id hp d one) hE
  have hl := annihilate_ideal_liftLeft hq hp (Tuple.permutes_power d f hq) l (complement_tensor f hq ic)
  have hr := annihilate_ideal_liftRight hq hp (Tuple.permutes_power d f hp) r (complement_tensor f hp ie)
  exact D.fromSeeds_product_tests J (d := d) (f := f) hq hp hl hr

#print axioms complement_tensor
#print axioms complement_product

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
