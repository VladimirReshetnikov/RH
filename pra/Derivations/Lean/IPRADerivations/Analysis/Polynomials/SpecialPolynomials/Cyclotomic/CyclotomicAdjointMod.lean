import IPRADerivations.Algebra.QuadraticAdjointCongruence
import IPRADerivations.Algebra.QuadraticRectangleMod
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicAdjoint

/-! # Congruence of cyclotomic adjoints

A common order and matrix size give the same inverse-power matrix.
At position (i,j) the two products only need the conjugated entries
of coefficient row j U + i to agree modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (congr congr_trans congr_symm congr_of_eq congr_conj rectMod subst_rectMod rect_mod_at
    conjugateTranspose conjugate_transpose_at conjArgs product_mod_right)
open CyclotomicPowerMatrix (inversePowers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem adjoint_mod (A B : QBody) (order size : PTm 2) (P U x y p q K i j h : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (hp : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hp' : Γ ⊢[PRAAx] inst2 order zero y ≐ P) (hu' : Γ ⊢[PRAAx] inst2 size zero y ≐ U)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U)
    (e : Γ ⊢[PRAAx] rectMod A B K (U*U) (phi P) (pairT p x) (pairT q y)) :
    Γ ⊢[PRAAx] congr ((adjoint A order size).cell (i*U+j) h (pairT p x))
      ((adjoint B order size).cell (i*U+j) h (pairT q y)) K := by
  refine congr_trans (congr_of_eq hk (adjoint_at A order size P U x p i j h hp hu hj))
    (congr_trans ?_ (congr_symm (congr_of_eq hk (adjoint_at B order size P U y q i j h hp' hu' hj))))
  refine product_mod_right inversePowers (conjugateTranspose A) (conjugateTranspose B)
    (ZT.ofNat zero) (ZT.ofNat one) K (phi P) h (j*U+i) (j*U+i)
    P (conjArgs (ZT.ofNat one) (pairT p x)) (conjArgs (ZT.ofNat one) (pairT q y)) hk ?_
  have hr := Order.mul_add_lt_mul hj hi
  ipra_enter [hl] with [hk,e,hr] using [subst_rectMod,phi,subst_pairT,conjArgs,ZT.ofNat,one]
  ipra_scope l sh Δ shifting [P,U,x,y,p,q,i,j,K]
  have c := rect_mod_at A B K' (U'*U') (phi P') (pairT p' x') (pairT q' y') (j'*U'+i') l e hr hl
  exact congr_trans (congr_of_eq hk (conjugate_transpose_at A (ZT.ofNat one) (j'*U'+i') l (pairT p' x')))
    (congr_trans (congr_conj (ZT.ofNat one) hk c)
      (congr_symm (congr_of_eq hk (conjugate_transpose_at B (ZT.ofNat one) (j'*U'+i') l (pairT q' y')))))

#print axioms adjoint_mod

end LeanProofs.IPRA.Analysis.CyclotomicFrame
