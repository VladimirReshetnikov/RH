import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLiftMotion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLiftTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSeedMotion

/-! # Passing a local annihilator to a two-sided ideal

A stable table and the identity on the other factor give a closed
family of columns. A local test that kills the table therefore kills
the projector onto the full two-sided ideal of its lift. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (args total total_product toProduct)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalKroneckerProduct (liftPair)
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)
open RationalPermutationSum (permutes permutes_identity)
open RationalTensorPower (stableColumns stable_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f W Y x y S l : PTm n}
  {σ σ' τ τ' : PTm 2}

private theorem annihilate_closed {z k : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] permutes σ σ' (total q p d f) z)
    (c : Γ ⊢[PRAAx] orbitClosed σ W (total q p d f) (args q p d f) z)
    (size : Γ ⊢[PRAAx] total q p d f ≐ k)
    (a : Γ ⊢[PRAAx] matEq (matMul S W l (total q p d f) k) (zeroMat l k) l k) :
    let N := total q p d f
    Γ ⊢[PRAAx] matEq (matMul S (ideal W N k (args q p d f)) l N N) (zeroMat l N) l N := by
  dsimp only
  ipra_rw [size.eqSymm] at a using [subst_matEq,subst_matMul,subst_zeroMat]
  ipra_rw [size.eqSymm] using [subst_matEq,subst_matMul,subst_ideal]
  exact annihilate_ideal_of_orbitClosed hq hp h c a

theorem annihilate_ideal_liftPair (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hσ : Γ ⊢[PRAAx] permutes σ σ' (Tuple.total q d f) x)
    (hτ : Γ ⊢[PRAAx] permutes τ τ' (Tuple.total p d f) y)
    (hW : Γ ⊢[PRAAx] stableColumns σ W q d f x)
    (hY : Γ ⊢[PRAAx] stableColumns τ Y p d f y)
    (a : let A := Tuple.total q d f
         let B := Tuple.total p d f
         let N := total q p d f
         let V := liftPair toProduct (args q p d f) N W Y A A B B
         Γ ⊢[PRAAx] matEq (matMul S V l N (A*B)) (zeroMat l (A*B)) l (A*B)) :
    let A := Tuple.total q d f
    let B := Tuple.total p d f
    let N := total q p d f
    let u := args q p d f
    let V := liftPair toProduct u N W Y A A B B
    Γ ⊢[PRAAx] matEq (matMul S (ideal V N (A*B) u) l N N) (zeroMat l N) l N :=
  annihilate_closed hq hp (permutes_joint hq hp hσ hτ) (orbitClosed_liftPair hq hp hσ hτ hW hY)
    (total_product d f hq hp) a

theorem annihilate_ideal_liftLeft (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hσ : Γ ⊢[PRAAx] permutes σ σ' (Tuple.total q d f) x)
    (hW : Γ ⊢[PRAAx] stableColumns σ W q d f x)
    (a : let A := Tuple.total q d f
         Γ ⊢[PRAAx] matEq (matMul S W A A A) (zeroMat A A) A A) :
    let A := Tuple.total q d f
    let B := Tuple.total p d f
    let N := total q p d f
    let V := ideal (liftLeft q p d f W A) N (A*B) (args q p d f)
    Γ ⊢[PRAAx] matEq (matMul (liftLeftTest q p d f S) V N N N) (zeroMat N N) N N :=
  annihilate_ideal_liftPair hq hp hσ (permutes_identity _ zero) hW (stable_id hp d f)
    (annihilate_liftLeft (d := d) (f := f) hq hp a)

theorem annihilate_ideal_liftRight (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hτ : Γ ⊢[PRAAx] permutes τ τ' (Tuple.total p d f) y)
    (hY : Γ ⊢[PRAAx] stableColumns τ Y p d f y)
    (a : let B := Tuple.total p d f
         Γ ⊢[PRAAx] matEq (matMul S Y B B B) (zeroMat B B) B B) :
    let A := Tuple.total q d f
    let B := Tuple.total p d f
    let N := total q p d f
    let V := ideal (liftRight q p d f Y B) N (A*B) (args q p d f)
    Γ ⊢[PRAAx] matEq (matMul (liftRightTest q p d f S) V N N N) (zeroMat N N) N N :=
  annihilate_ideal_liftPair hq hp (permutes_identity _ zero) hτ (stable_id hq d f) hY
    (annihilate_liftRight (d := d) (f := f) hq hp a)

#print axioms annihilate_ideal_liftPair
#print axioms annihilate_ideal_liftLeft
#print axioms annihilate_ideal_liftRight

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
