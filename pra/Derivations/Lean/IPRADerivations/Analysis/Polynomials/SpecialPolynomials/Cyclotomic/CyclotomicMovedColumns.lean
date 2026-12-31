import IPRADerivations.Algebra.QuadraticBlockAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMovedFrame

/-! # Column signs of a moved inverse

Every column in a regular block is obtained from the first by a power
shift. The column sign commutes with that shift and with multiplication
on the left by the adjoint of the translation. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftZ)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (qt_trans qt_symm qt_scale signedColumns signature recover_column selector product_scale_right
    diagonal mul_at)
open CyclotomicPowerMatrix (powerMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem target_signed (σ : ZB) (A : QBody) (size : PTm 2) (P U V p x s j l : PTm n)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hp : Γ ⊢[PRAAx] le one P)
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j U)
    (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    let z := pairT p (frameArgs P U V x)
    Γ ⊢[PRAAx] QT.eqFm ((target (signedColumns σ A size)).cell s (j*phi P+l) z)
      (scale (σ.val j x) ((target A).cell s (j*phi P+l) z)) := by
  intro z
  have d : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi P)) ⟶
      QT.eqFm (powerMatrix.cell (var 0) (Syn.shift zero) (Syn.shift (pairT l P)))
        (selector (ZT.ofNat one) (Syn.shift l) (var 0))) := by
    ipra_enter [hk] with [hp,hl] using [phi,subst_pairT]
    exact first_column _ _ _ hp hl hk
  let a := ZT.ofNat (zero : PTm n)
  let b := ZT.ofNat (one : PTm n)
  have h (B : QBody) := recover_column powerMatrix (target B) a b U U (phi P) (pairT l P)
    z s j l hs hj hl (target_respects B a b P U V l x p hp hl) d
  refine qt_trans (qt_symm (h (signedColumns σ A size))) (qt_trans
    (product_scale_right (diagonal powerMatrix) (target (signedColumns σ A size)) (target A)
      a b (σ.val j x) (U*phi P) s (j*phi P+zero) (QBody.diagonalArgs (phi P) (pairT l P)) z z ?_)
    (qt_scale _ (h A)))
  ipra_enter [hr] with [hu,hp,hj] using [z,frameArgs,subst_pairT,subst_inst2,phi,liftZ,ZB.subst_val]
  ipra_scope r sh Δ shifting [P,U,V,x,p,j]
  have e (B : QBody) := source_full B P' V' U' x' p' r j' hp hr
  exact qt_trans (qt_symm (e (signedColumns σ A size)))
    (qt_trans (source_signed σ A size P' U' V' p' x' j' r hu hj hr) (qt_scale _ (e A)))

def dualProduct (f : PTm 2) (M : QBody) (size other : PTm 2) :=
  frameProduct (adjoint M orderField size) (adjoint (diagonalFrame f size) orderField size)
    diagonalParameter orderField size other

theorem moved_inverse_column (f size other : PTm 2) (M : QBody) (T P U V x p s j l : PTm n)
    (ht : Γ ⊢[PRAAx] inst2 diagonalParameter zero x ≐ T)
    (ho : Γ ⊢[PRAAx] inst2 orderField zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 other zero x ≐ V)
    (hp : Γ ⊢[PRAAx] le one P) (hs : Γ ⊢[PRAAx] lt s (U*phi P))
    (hj : Γ ⊢[PRAAx] lt j U) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      ((target (movedInverse f M size other)).cell s (j*phi P+l) (pairT p (frameArgs P U V x)))
      (scale ((signature f).val j x)
        ((target (dualProduct f M size other)).cell s (j*phi P+l) (pairT p (frameArgs P U V x)))) := by
  let R := adjoint M orderField size
  let A := adjoint (diagonalFrame f size) orderField size
  let z := pairT p (frameArgs P U V x)
  have h (B : QBody) := qt_trans
    (target_product_frame R B diagonalParameter orderField size other T P U V p x s (j*phi P+l)
      ht ho hu hv hp hs (Order.mul_add_lt_mul hj hl))
    (mul_at (target R) (target B) (-ZT.ofNat T) (ZT.ofNat one) (U*phi P) s (j*phi P+l) z z)
  refine qt_trans (h (signedColumns (signature f) A size)) (qt_trans
    (product_scale_right (target R) (target (signedColumns (signature f) A size)) (target A)
      (-ZT.ofNat T) (ZT.ofNat one) ((signature f).val j x) (U*phi P) s (j*phi P+l) z z z ?_)
    (qt_scale _ (qt_symm (h A))))
  ipra_enter [hr] with [hu,hp,hj,hl] using [z,frameArgs,subst_pairT,subst_inst2,phi,liftZ,ZB.subst_val]
  ipra_scope r sh Δ
  exact target_signed (signature f) A size (sh P) (sh U) (sh V) (sh p) (sh x) r (sh j) (sh l)
    hu hp hr hj hl

#print axioms target_signed
#print axioms moved_inverse_column

end LeanProofs.IPRA.Analysis.CyclotomicFrame
