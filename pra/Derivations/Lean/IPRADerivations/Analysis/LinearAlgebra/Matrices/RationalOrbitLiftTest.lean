import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealBasis

/-! # Tensor tests for lifted seed matrices

Undo the simultaneous row enumeration before applying the tensor
product of two tests. Annihilation on either factor then suffices
for annihilation of the lifted seed matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalKroneckerProduct

theorem matKron_zero_right (A m s u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron A (zeroMat u v) m s u v) (zeroMat (m*u) (s*v)) (m*u) (s*v) :=
  matEq_trans (matKron_congr_matEq (matEq_refl A m s) (matEq_symm (matSub_self (zeroMat u v) u v)))
    (matEq_trans (matKron_sub_right _ _ _ _ _ _ _) (matSub_self _ _ _))

end RationalKroneckerProduct

namespace RationalProjectedEnergy.Regular

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total args toProduct ofProduct total_product permutes_product)
open RationalKroneckerProduct (matKron subst_matKron liftPair matMul_matKron
  matKron_congr_matEq matKron_zero_left matKron_zero_right)
open RationalPermutationMatrix (matrix subst_matrix mul_inverse)

variable {q p d f S W : PTm n}

def liftPairTest (q p d f S T : PTm n) :=
  let A := Tuple.total q d f
  let B := Tuple.total p d f
  let N := total q p d f
  matMul (matKron S T A A B B) (matrix ofProduct N (args q p d f)) N N N

def liftLeftTest (q p d f S : PTm n) :=
  liftPairTest q p d f S (identityMat (Tuple.total p d f))

def liftRightTest (q p d f S : PTm n) :=
  liftPairTest q p d f (identityMat (Tuple.total q d f)) S

ipra_subst liftPairTest [subst_matMul,subst_matKron,subst_matrix,Tuple.subst_total,
  Simultaneous.subst_total,Simultaneous.subst_args]
ipra_subst [liftLeftTest,liftRightTest] [subst_liftPairTest,subst_identityMat,Tuple.subst_total]

theorem annihilate_liftPair (S T W Z d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : let A := Tuple.total q d f
         let B := Tuple.total p d f
         Γ ⊢[PRAAx] matEq (matKron (matMul S W A A A) (matMul T Z B B B) A A B B)
           (zeroMat (A*B) (A*B)) (A*B) (A*B)) :
    let A := Tuple.total q d f
    let B := Tuple.total p d f
    let N := total q p d f
    let L := liftPair toProduct (args q p d f) N W Z A A B B
    Γ ⊢[PRAAx] matEq (matMul (liftPairTest q p d f S T) L N N (A*B))
      (zeroMat N (A*B)) N (A*B) := by
  intro A B N L
  have size : Γ ⊢[PRAAx] N ≐ A*B := total_product d f hq hp
  have perm := permutes_product d f hq hp
  have back := matMul_inverse_pair_left (matKron W Z A A B B) (A*B)
    (mul_inverse perm.andE₂.andE₁ perm.andE₂.andE₂.andE₂)
  refine matEq_trans (matMul_replace_right (matKron S T A A B B) N back) ?_
  ipra_rw [size] using [subst_matEq,subst_matMul,subst_zeroMat]
  exact matEq_trans (matMul_matKron S T W Z A A A B B B) h

theorem annihilate_liftLeft (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : let A := Tuple.total q d f
         Γ ⊢[PRAAx] matEq (matMul S W A A A) (zeroMat A A) A A) :
    let A := Tuple.total q d f
    let B := Tuple.total p d f
    let N := total q p d f
    Γ ⊢[PRAAx] matEq (matMul (liftLeftTest q p d f S) (liftLeft q p d f W A) N N (A*B))
      (zeroMat N (A*B)) N (A*B) := by
  intro A B N
  refine annihilate_liftPair S (identityMat B) W (identityMat B) d f hq hp ?_
  exact matEq_trans (matKron_congr_matEq h (matEq_refl _ _ _)) (matKron_zero_left _ _ _ _ _)

theorem annihilate_liftRight (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : let B := Tuple.total p d f
         Γ ⊢[PRAAx] matEq (matMul S W B B B) (zeroMat B B) B B) :
    let A := Tuple.total q d f
    let B := Tuple.total p d f
    let N := total q p d f
    Γ ⊢[PRAAx] matEq (matMul (liftRightTest q p d f S) (liftRight q p d f W B) N N (A*B))
      (zeroMat N (A*B)) N (A*B) := by
  intro A B N
  refine annihilate_liftPair (identityMat A) S (identityMat A) W d f hq hp ?_
  exact matEq_trans (matKron_congr_matEq (matEq_refl _ _ _) h) (matKron_zero_right _ _ _ _ _)

#print axioms annihilate_liftPair
#print axioms annihilate_liftLeft
#print axioms annihilate_liftRight

end RationalProjectedEnergy.Regular
end LeanProofs.IPRA.Analysis
