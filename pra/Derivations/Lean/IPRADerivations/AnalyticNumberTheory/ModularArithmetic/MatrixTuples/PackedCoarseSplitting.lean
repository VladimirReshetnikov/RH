import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCommutingTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation

/-! # Splitting the image of the coarse sum

The composite of two maps only has to recover common fixed
columns. This gives a factorization for every scalar weight.
An away test commutes with the weighted sum and therefore
preserves any rectangular family fixed by it. -/

set_option autoImplicit false
set_option maxHeartbeats 1310000
set_option maxRecDepth 28300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (commute_scale)
open RationalMatrixAlgebra
open RationalMatrixFamilies (commutes_sum_kept)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {p d a h m y k E D R U c : PTm n}

def kernelRetraction (A : PTm 2) (p d a h m y k E D : PTm n) :=
  let M := Syn.shift m
  let K := Syn.shift k
  Fm.all (kernelFixed A (Syn.shift p) (Syn.shift d) (Syn.shift a) (Syn.shift h)
    M (Syn.shift y) (var 0) ⟶
    matEq (var 0) (matMul (Syn.shift E) (matMul (Syn.shift D) (var 0) K M M) M K M) M M)

ipra_subst kernelRetraction [Syn.shift_subst,Syn.subst_shift,subst_kernelFixed,subst_matEq,subst_matMul]

theorem kernelRetraction.factor (c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a d h)) d m y)
    (split : Γ ⊢[PRAAx] kernelRetraction A p d a h m y k E D) :
    let J := identityOperator A p d a h c m y
    Γ ⊢[PRAAx] matEq J (matMul E (matMul D J k m m) m k m) m m := by
  have fix := identityOperator.fixed c hp act
  ipra_elim split at (identityOperator A p d a h c m y) with [fix] using
    [kernelRetraction,subst_kernelFixed,subst_matEq,subst_matMul]

theorem commutingTest.coarseSum (c : PTm n)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a d h)) d m y U) :
    let J := identityOperator A p d a h c m y
    Γ ⊢[PRAAx] matEq (matMul U J m m m) (matMul J U m m m) m m :=
  commute_scale c (commutes_sum_kept (coarseTag deepLifts) (unit p d)
    (coarseData p a d h) (commutingTest.preserves comm))

theorem commutingTest.kernelImage
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a d h)) d m y U)
    (fix : Γ ⊢[PRAAx] matEq (matMul (identityOperator A p d a h c m y) R m m k) R m k) :
    let J := identityOperator A p d a h c m y
    Γ ⊢[PRAAx] matEq (matMul J (matMul U R m m k) m m k) (matMul U R m m k) m k := by
  have sw := matEq_symm (commutingTest.coarseSum c comm)
  dsimp only
  ipra_mat_mul [sw,fix]

#print axioms kernelRetraction.factor
#print axioms commutingTest.coarseSum
#print axioms commutingTest.kernelImage

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
