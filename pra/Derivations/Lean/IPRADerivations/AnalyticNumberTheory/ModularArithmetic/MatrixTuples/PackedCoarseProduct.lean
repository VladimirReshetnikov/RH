import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseRepresentative
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisProduct

/-! # Multiplication of lifts on the identity sum

The entrywise section need not preserve multiplication. The
discrepancy disappears on the common fixed columns, so multiplying
two lifts and then applying the sum gives the action of a single lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 26400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {p d a h x z w l r t m y : PTm n}

theorem coarseLift.reduce (a h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] lt x (size p d d)) :
    Γ ⊢[PRAAx] changeBase (pw p (signatureDepth a d h)) p d d (coarseLift p d a h x) ≐ x :=
  changeBase_section (le_trans Common.one_le_two hp.andE₁)
    (le_base_pw (signatureDepth_pos a d h)) hx

theorem identityOperator.liftProduct (c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a d h)) d m y)
    (bx : Γ ⊢[PRAAx] basisChange p d x l) (bz : Γ ⊢[PRAAx] basisChange p d z r)
    (bw : Γ ⊢[PRAAx] basisChange p d w t) (e : Γ ⊢[PRAAx] mul p d d d x z ≐ w) :
    let F := fun u => inst2 A (coarseLift p d a h u) y
    let J := identityOperator A p d a h c m y
    Γ ⊢[PRAAx] matEq (matMul (matMul (F x) (F z) m m m) J m m m)
      (matMul (F w) J m m m) m m := by
  have hk := signatureDepth_pos (Γ := Γ) a d h
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have X := (coarseTag.lift a h hp bx).andE₁
  have Z := (coarseTag.lift a h hp bz).andE₁
  have W := (coarseTag.lift a h hp bw).andE₁
  have u := multiplicativeAction.atIndex act X.andE₁ Z.andE₁
  refine matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm u))
    (identityOperator.congr_lifts c hp act (basisChange_comp hq Z X) W ?_)
  exact ipra_chain [changeBase_mul _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)
    (le_trans Common.one_le_two hq) (Common.dvd_pw p hk),
    mul_eq _ _ _ _ (coarseLift.reduce a h hp bx.andE₁) (coarseLift.reduce a h hp bz.andE₁),
    e, ← coarseLift.reduce a h hp bw.andE₁]

#print axioms coarseLift.reduce
#print axioms identityOperator.liftProduct

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
