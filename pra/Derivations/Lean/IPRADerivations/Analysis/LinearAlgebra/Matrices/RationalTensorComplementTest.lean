import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLiftAnnihilation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSeedAnnihilation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelIdealTest

/-! # The complementary tensor test on a product of regular kernels

Use a stable ambient factor at each prime and keep tensors
with a marked factor at both primes. The tensor product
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

theorem complement_tensor_of_ambient (A f : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ic : Γ ⊢[PRAAx] idempotent C (Tuple.total p d one)) :
    let m := Tuple.total p d f
    Γ ⊢[PRAAx] matEq (matMul (complementTest p d f C) (tensorSeeds p d f A C) m m m)
      (zeroMat m m) m m :=
  annihilate_tensorSeeds (d := d) A f hp (idempotent_complement ic).andE₂.andE₂

theorem complement_product_of_stable {A B : PTm n} (D J : ProjectionData n) (f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] stable A q d one) (hB : Γ ⊢[PRAAx] stable B p d one)
    (hC : Γ ⊢[PRAAx] stable C q d one) (hE : Γ ⊢[PRAAx] stable E p d one)
    (ic : Γ ⊢[PRAAx] idempotent C (Tuple.total q d one))
    (ie : Γ ⊢[PRAAx] idempotent E (Tuple.total p d one)) :
    let m := Tuple.total q d f
    let r := Tuple.total p d f
    let N := total q p d f
    let u := args q p d f
    let W := tensorSeeds q d f A C
    let Y := tensorSeeds p d f B E
    let K := D.fromSeeds (liftLeft q p d f W m) (m*r) N u
    let L := J.fromSeeds (liftRight q p d f Y r) (m*r) N u
    let P := K.regularProduct L N u
    let S := liftLeftTest q p d f (complementTest q d f C)
    let T := liftRightTest q p d f (complementTest p d f E)
    Γ ⊢[PRAAx] matEq (matMul S P N N N) (zeroMat N N) N N ⋏
      matEq (matMul T P N N N) (zeroMat N N) N N := by
  have left := annihilate_ideal_liftLeft hq hp (Tuple.permutes_power d f hq)
    (stable_tensorSeeds f hq hA hC) (complement_tensor_of_ambient A f hq ic)
  have right := annihilate_ideal_liftRight hq hp (Tuple.permutes_power d f hp)
    (stable_tensorSeeds f hp hB hE) (complement_tensor_of_ambient B f hp ie)
  exact D.fromSeeds_product_tests J (d := d) (f := f) hq hp left right

theorem complement_tensor (f : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (idem : Γ ⊢[PRAAx] idempotent C (Tuple.total p d one)) :
    let A := Tuple.total p d f
    let W := tensorSeeds p d f (identityMat (Tuple.total p d one)) C
    Γ ⊢[PRAAx] matEq (matMul (complementTest p d f C) W A A A) (zeroMat A A) A A :=
  complement_tensor_of_ambient (identityMat (Tuple.total p d one)) f hp idem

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
      matEq (matMul T P N N N) (zeroMat N N) N N :=
  complement_product_of_stable D J f hq hp (stable_id hq d one) (stable_id hp d one) hC hE ic ie

#print axioms complement_tensor_of_ambient
#print axioms complement_product_of_stable
#print axioms complement_tensor
#print axioms complement_product

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
