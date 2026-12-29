import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseInvariants
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedAverage

/-! # The average over the kernel of reduction

The identity residue has positive multiplicity. Normalizing by
its reciprocal makes the operator a projection onto the common
fixed columns. Other normalizations still have fixed image. -/

set_option autoImplicit false
set_option maxHeartbeats 1230000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count subst_count)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber.ClassList (listed)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDivision (reciprocal subst_reciprocal)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixFamilies (kept arguments subst_arguments selectedFixed selectedAverage)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {p d a h m y : PTm n}

def kernelOrder (p d a h : PTm n) :=
  count (coarseTag deepLifts) (keyCount p a d h) (coarseData p a d h) (unit p d)

def kernelWeight (p d a h : PTm n) := reciprocal (natCode (kernelOrder p d a h))

ipra_subst kernelOrder [subst_count,subst_keyCount,subst_coarseData,subst_unit]
ipra_subst kernelWeight [subst_reciprocal,subst_natCode,subst_kernelOrder]

theorem kernelOrder_pos (d a h : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (kernelOrder p d a h) := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (signatureDepth a d h)
  exact le_trans (Common.one_le_succ _)
    (listed (coarseTag deepLifts) _ (coarseData p a d h) (unit p d) _
      (unit_lt d hq) (coarseTag.identity a d h hp)).andE₁

private theorem fixedSum (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a d h)) d m y) :
    Γ ⊢[PRAAx] kernelFixed A p d a h m y
      (matSum (kept (coarseTag deepLifts) A) (keyCount p a d h)
        (arguments (unit p d) m (coarseData p a d h) y) m) := by
  have e := coarseTag.fixedSum hp act
  dsimp only at e
  unfold actionFiber at e
  ipra_rw [coarseTag.identity a d h hp] at e using [subst_kernelFixed,subst_matSum,subst_arguments]
  exact e

theorem identityOperator.fixed (c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a d h)) d m y) :
    Γ ⊢[PRAAx] kernelFixed A p d a h m y (identityOperator A p d a h c m y) :=
  selectedFixed.scale c (fixedSum hp act)

theorem identityOperator.projection (W : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a d h)) d m y) :
    let J := identityOperator A p d a h (kernelWeight p d a h) m y
    Γ ⊢[PRAAx] idempotent J m ⋏
      Fm.iff (kernelFixed A p d a h m y W) (matEq (matMul J W m m m) W m m) := by
  have hc := kernelOrder_pos d a h hp
  have inv := fixedSum hp act
  exact .andI (selectedAverage.idempotent hc inv) (selectedAverage.fixed_iff W hc inv)

#print axioms kernelOrder_pos
#print axioms identityOperator.fixed
#print axioms identityOperator.projection

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
