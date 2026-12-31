import IPRADerivations.Algebra.QuadraticTileIntertwining
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBlockAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInversePairing
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMatrixBlocks

/-! # Adjoint of a cyclotomic multiplication block

Work over the quadratic coefficient ring. Conjugating the coefficients
and reversing powers computes the adjoint for the Ramanujan trace
pairing, including the transpose of the two block indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable (cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan (traceKernel traceKernel_symm)
open LeanProofs.IPRA.QBody
open CyclotomicPowerMatrix (powerMatrix inversePowers trace_inverse_action)
open QuadraticMonicBlocks (block regular_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem target_tile (A : QBody) (P U V x p i j h l : PTm n)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((tile (target A)).cell h l
      (tileArgs (phi P) i j (pairT p (frameArgs P U V x))))
      (block A (cyclotomicRow P) (phi P) h l (pairT (i*U+j) (pairT p x))) :=
  qt_trans (tile_at _ _ _ _ _ _ _)
    (qt_trans (target_read _ _ _ _ _ _ _ _) (regular_at _ _ _ _ _ _ _ _ _ hh hl))

private theorem conjugate_tile (A : QBody) (a b : ZT n) (P U V x p i j h l : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] lt h (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((tile (conjugateTranspose (target A))).cell h l
        (tileArgs (phi P) i j (conjArgs b (pairT p (frameArgs P U V x)))))
      ((powerMatrix.mul (conjugateTranspose A)).cell l (j*U+i)
        (mulArgs a b (phi P) (pairT h P) (conjArgs b (pairT p x)))) := by
  have e := qt_trans (target_read (Γ := Γ) A P U V x p (j*phi P+l) (i*phi P+h))
    (regular_at A _ _ _ _ _ _ _ _ hl hh)
  refine qt_trans (tile_at _ _ _ _ _ _ _) (qt_trans (conjugate_transpose_at _ _ _ _ _)
    (qt_trans ?_ (qt_trans (conjugate_block_power A a b P l h (j*U+i) (pairT p x) hp hl hh)
      (qt_symm (mul_at _ _ _ _ _ _ _ _ _)))))
  apply QT.derive a b
  rw [QT.toQ_conj,QT.toQ_conj,QT.toQ_eq _ _ e]

theorem regular_adjoint (A : QBody) (order size : PTm 2) (a : ZT n)
    (P U V x p i j h l : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hp : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j U)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    let z := pairT p (frameArgs P U V x)
    Γ ⊢[PRAAx] QT.eqFm
      (product (tile (conjugateTranspose (target A))) (integerMatrix traceKernel) a (ZT.ofNat one)
        (phi P) h l (tileArgs (phi P) i j (conjArgs (ZT.ofNat one) z)) P)
      (product (integerMatrix traceKernel) (tile (target (adjoint A order size))) a (ZT.ofNat one)
        (phi P) h l P (tileArgs (phi P) i j z)) := by
  intro z
  let b : ZT n := ZT.ofNat one
  let R := integerMatrix traceKernel
  let C := tile (conjugateTranspose (target A))
  let W := conjugateTranspose A
  let y := conjArgs b (pairT p x)
  let m := phi P
  refine qt_trans (product_flip _ _ _ _ _ _ _ _ _)
    (qt_trans (product_congr R.transpose R C.transpose (powerMatrix.mul W) a b m l l h (j*U+i)
      P P (tileArgs m i j (conjArgs b z)) (mulArgs a b m (pairT h P) y) ?_ ?_) ?_)
  · ipra_enter [_hr] with [hp]
    ipra_scope r sh Δ
    refine qt_trans (R.transpose_at r (sh l) (sh P)) ?_
    simp only [R,integerMatrix,cell,val,ZB.val_zero]
    exact .andI (traceKernel_symm _ _ _ hp) (ZT.eq_refl _)
  · ipra_enter [hr] with [hp,hh] using [m,y,z,mulArgs,tileArgs,subst_args,subst_pairT,frameArgs,
      conjArgs,phi,liftZ]
    ipra_scope r sh Δ
    exact qt_trans (C.transpose_at _ _ _)
      (conjugate_tile A (liftZ a) (liftZ b) (sh P) (sh U) (sh V) (sh x) (sh p) (sh i) (sh j)
        (sh h) r hp hh hr)
  refine qt_trans (trace_inverse_action W a b P h l (j*U+i) y hp hh hl)
    (product_right _ _ _ _ _ _ _ _ _ _ _ _ ?_)
  ipra_enter [hr] with [hp,hj,hl,ho,hu] using [z,b,y,m,mulArgs,tileArgs,frameArgs,conjArgs,
    subst_args,subst_pairT,subst_inst2,phi,liftZ,ZT.subst_ofNat]
  ipra_scope r sh Δ
  exact qt_trans (mul_at _ _ _ _ _ _ _ _ _) (qt_symm (qt_trans (target_tile _ _ _ _ _ _ _ _ _ _ hr hl)
    (adjoint_block_power A order size (liftZ a) (sh P) (sh U) (sh x) (sh p)
      (sh i) (sh j) r (sh l) ho hu hp hj hr hl)))

#print axioms target_tile
#print axioms regular_adjoint

end LeanProofs.IPRA.Analysis.CyclotomicFrame
