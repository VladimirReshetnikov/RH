import IPRADerivations.Algebra.QuadraticDiagonalAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicOperatorEntry

/-! # Tiles of the frame operator and its conjugate transpose

The tile sending input (r,s) to output (i,j) is the product of
regular blocks Aᵢᵣ and Bₛⱼ. The reversed tile of the conjugate
transpose is the conjugate transpose of this same product. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (tile tileArgs tile_at mulArgs mul_at conjugateTranspose conjArgs conjugate_transpose_at
    qt_trans qt_symm qt_conjugate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem operator_tile (A B : QBody) (T P U V x p i j h r s k : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j V) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (hr : Γ ⊢[PRAAx] lt r U) (hs : Γ ⊢[PRAAx] lt s V) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      ((tile (operator A B)).cell h k (tileArgs (phi P) (i*V+j) (r*V+s)
        (pairT p (operatorArgs T P U V x))))
      (((tile (target A)).mul (tile (target B))).cell h k
        (mulArgs (-ZT.ofNat T) (ZT.ofNat one) (phi P)
          (tileArgs (phi P) i r (pairT p (frameArgs P U V x)))
          (tileArgs (phi P) s j (pairT p (frameArgs P V U x))))) :=
  qt_trans (tile_at (operator A B) _ _ _ _ h k)
    (qt_trans (operator_entry A B T P U V x p i j h r s k hp hj hh hr hs hk)
      (qt_symm (mul_at (tile (target A)) (tile (target B)) (-ZT.ofNat T) (ZT.ofNat one) _ h k _ _)))

theorem operator_tile_adjoint (A B : QBody) (T P U V x p i j h r s k : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j V) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (hr : Γ ⊢[PRAAx] lt r U) (hs : Γ ⊢[PRAAx] lt s V) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      ((tile (conjugateTranspose (operator A B))).cell k h (tileArgs (phi P) (r*V+s) (i*V+j)
        (conjArgs (ZT.ofNat one) (pairT p (operatorArgs T P U V x)))))
      ((conjugateTranspose ((tile (target A)).mul (tile (target B)))).cell k h
        (conjArgs (ZT.ofNat one) (mulArgs (-ZT.ofNat T) (ZT.ofNat one) (phi P)
          (tileArgs (phi P) i r (pairT p (frameArgs P U V x)))
          (tileArgs (phi P) s j (pairT p (frameArgs P V U x)))))) :=
  qt_trans (qt_symm (QBody.conjugate_tile_at (operator A B) (ZT.ofNat one)
    (phi P) (r*V+s) (i*V+j) k h (pairT p (operatorArgs T P U V x))))
    (qt_trans (conjugate_transpose_at (tile (operator A B)) (ZT.ofNat one) h k _)
      (qt_trans (qt_conjugate (ZT.ofNat one)
        (operator_tile A B T P U V x p i j h r s k hp hj hh hr hs hk))
        (qt_symm (conjugate_transpose_at _ (ZT.ofNat one) h k _))))

#print axioms operator_tile
#print axioms operator_tile_adjoint

end LeanProofs.IPRA.Analysis.CyclotomicFrame
