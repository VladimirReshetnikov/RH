import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMovedColumns

/-! # Signed adjoints of translated multiplication blocks

The unsigned reverse frame is the adjoint of the product.
The stored reverse frame multiplies its columns by signs. Moving
one sign to the other side of the identity uses only its square. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan (traceKernel)
open LeanProofs.IPRA.QBody
  (qt_trans qt_symm qt_scale integerMatrix signature sign_at signature_signs scale_sign_twice
   tile tile_at tileArgs tile_gram_conjugate tile_gram_left product_scale_right
   scaledAdjoint scaledAdjointRow scaledAdjointEntry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem moved_tile_at (f size other : PTm 2) (M : QBody) (T P U V x p i j h k : PTm n)
    (ht : Γ ⊢[PRAAx] inst2 diagonalParameter zero x ≐ T)
    (ho : Γ ⊢[PRAAx] inst2 orderField zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 other zero x ≐ V)
    (hp : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    let m := phi P
    let z := pairT p (frameArgs P U V x)
    Γ ⊢[PRAAx] scaledAdjointEntry (tile (target (moved f M size other)))
      (tile (target (movedInverse f M size other))) (integerMatrix traceKernel)
      (-ZT.ofNat T) (ZT.ofNat one) ((signature f).val j x) m (tileArgs m j i z) (tileArgs m i j z) P h k := by
  intro m z
  let e := (signature f).val j x
  let R := integerMatrix traceKernel
  let D := target (dualProduct f M size other)
  let B := target (movedInverse f M size other)
  have he := sign_at (signature f) U x j (signature_signs _ _ _) hj
  have c := frame_product_adjoint (diagonalFrame f size) M diagonalParameter orderField
    size other T P U V x p (i*m+h) (j*m+k) ht ho hu hv hp (Order.mul_add_lt_mul hi hh)
    (Order.mul_add_lt_mul hj hk)
  refine qt_trans (qt_symm (tile_gram_conjugate _ _ _ _ U m _ _ _ _ _ _ hj hk))
    (qt_trans c (qt_trans (tile_gram_left _ _ _ _ _ _ _ _ _ _ _ _ hi hh) (qt_symm ?_)))
  refine qt_trans (qt_scale e (product_scale_right R (tile B) (tile D) _ _ e m h k P
    (tileArgs m i j z) (tileArgs m i j z) ?_)) (scale_sign_twice _ _ he)
  ipra_enter [hr] with [ht,ho,hu,hv,hp,hi,hj,hk] using [e,z,m,tileArgs,frameArgs,subst_pairT,
    subst_inst2,phi,liftZ,ZB.subst_val]
  exact qt_trans (tile_at _ _ _ _ _ _ _)
    (qt_trans (moved_inverse_column f size other M _ _ _ _ _ _ _ _ _ ht ho hu hv hp
      (Order.mul_add_lt_mul hi hr) hj hk) (qt_scale _ (qt_symm (tile_at _ _ _ _ _ _ _))))

theorem moved_tile_adjoint (f size other : PTm 2) (M : QBody) (T P U V x p i j : PTm n)
    (ht : Γ ⊢[PRAAx] inst2 diagonalParameter zero x ≐ T)
    (ho : Γ ⊢[PRAAx] inst2 orderField zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 other zero x ≐ V)
    (hp : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    let m := phi P
    let z := pairT p (frameArgs P U V x)
    Γ ⊢[PRAAx] scaledAdjoint (tile (target (moved f M size other)))
      (tile (target (movedInverse f M size other))) (integerMatrix traceKernel)
      (-ZT.ofNat T) (ZT.ofNat one) ((signature f).val j x) m (tileArgs m j i z) (tileArgs m i j z) P := by
  intro m z
  unfold scaledAdjoint scaledAdjointRow
  ipra_enter [hh,hk] with [ht,ho,hu,hv,hp,hi,hj] using [m,z,tileArgs,frameArgs,subst_inst2,
    subst_pairT,phi,liftZ,ZT.subst_ofNat,ZT.subst_neg,ZB.subst_val]
  exact moved_tile_at f size other M _ _ _ _ _ _ _ _ _ _ ht ho hu hv hp hi hj hh hk

#print axioms moved_tile_at
#print axioms moved_tile_adjoint

end LeanProofs.IPRA.Analysis.CyclotomicFrame
