import IPRADerivations.Algebra.QuadraticAdjointSymmetry
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRegularAdjoint

/-! # Adjoint of a product of polynomial frames

First assemble the adjoints of all multiplication blocks against
the repeated trace form. Then two polynomial frames act by a
product whose adjoint is obtained in the opposite order. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan (traceKernel)
open LeanProofs.IPRA.QBody
  (qt_trans qt_symm qt_conjugate qt_scale_one integerMatrix
   product product_left product_right product_indices tile_gram_left tile_gram_right
   conjugateTranspose conjugate_transpose_at conjArgs subst_conjArgs scaledAdjoint
   scaledAdjointRow scaledAdjointEntry scaled_adjoint_mul_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repeatedTrace := QBody.diagonal (integerMatrix traceKernel)

def repeatedArgs (P : PTm n) := QBody.diagonalArgs (phi P) P

ipra_subst repeatedArgs [QBody.diagonalArgs,phi,subst_pairT]

theorem regular_full_at (A : QBody) (order size : PTm 2) (a : ZT n) (P U V x p s t : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hp : Γ ⊢[PRAAx] le one P) (hs : Γ ⊢[PRAAx] lt s (U*phi P))
    (ht : Γ ⊢[PRAAx] lt t (U*phi P)) :
    let z := pairT p (frameArgs P U V x)
    Γ ⊢[PRAAx] scaledAdjointEntry (target A) (target (adjoint A order size)) repeatedTrace a
      (ZT.ofNat one) (ZT.ofNat one) (U*phi P) z z (repeatedArgs P) s t := by
  intro z
  let m := phi P
  let b : ZT n := ZT.ofNat one
  let R := integerMatrix traceKernel
  have i := ZB.rowMajor_index U m s hs
  have j := ZB.rowMajor_index U m t ht
  refine qt_trans (product_indices (conjugateTranspose (target A)) repeatedTrace a b (U*m) (conjArgs b z) (repeatedArgs P) i.andE₂.andE₂ j.andE₂.andE₂)
    (qt_trans (tile_gram_right (conjugateTranspose (target A)) R a b U m (quo s m) (quo t m)
      (rem s m) (rem t m) (conjArgs b z) P j.andE₁ j.andE₂.andE₁) ?_)
  exact qt_trans (regular_adjoint A order size a P U V x p _ _ _ _ ho hu hp
    j.andE₁ i.andE₂.andE₁ j.andE₂.andE₁)
    (qt_symm (qt_trans (qt_scale_one _) (qt_trans
      (product_indices repeatedTrace (target (adjoint A order size)) a b (U*m) (repeatedArgs P) z i.andE₂.andE₂ j.andE₂.andE₂)
      (tile_gram_left R (target (adjoint A order size)) a b U m (quo s m) (quo t m)
        (rem s m) (rem t m) P z i.andE₁ i.andE₂.andE₁))))

theorem regular_full (A : QBody) (order size : PTm 2) (a : ZT n) (P U V x p : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hp : Γ ⊢[PRAAx] le one P) :
    let z := pairT p (frameArgs P U V x)
    Γ ⊢[PRAAx] scaledAdjoint (target A) (target (adjoint A order size)) repeatedTrace a
      (ZT.ofNat one) (ZT.ofNat one) (U*phi P) z z (repeatedArgs P) := by
  intro z
  unfold scaledAdjoint scaledAdjointRow
  ipra_enter [hs,ht] with [ho,hu,hp] using [z,frameArgs,phi,subst_pairT,subst_inst2,
    subst_repeatedArgs,liftZ,ZT.subst_ofNat]
  ipra_scope [s,t] sh Δ
  exact regular_full_at A order size _ (sh P) (sh U) (sh V) (sh x) (sh p) s t ho hu hp hs ht

theorem frame_product_adjoint (A B : QBody) (t order size other : PTm 2) (T P U V x p s r : PTm n)
    (ht : Γ ⊢[PRAAx] inst2 t zero x ≐ T) (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 other zero x ≐ V)
    (hp : Γ ⊢[PRAAx] le one P) (hs : Γ ⊢[PRAAx] lt s (U*phi P))
    (hr : Γ ⊢[PRAAx] lt r (U*phi P)) :
    let z := pairT p (frameArgs P U V x)
    let C := frameProduct A B t order size other
    let D := frameProduct (adjoint B order size) (adjoint A order size) t order size other
    let b : ZT n := ZT.ofNat one
    Γ ⊢[PRAAx] QT.eqFm
      (product (conjugateTranspose (target C)) repeatedTrace (-ZT.ofNat T) b (U*phi P)
        s r (conjArgs b z) (repeatedArgs P))
      (product repeatedTrace (target D) (-ZT.ofNat T) b (U*phi P) s r (repeatedArgs P) z) := by
  intro z C D b
  let a := -ZT.ofNat T
  let v := productArgs T P U V p x
  have h := scaled_adjoint_mul_at _ _ _ _ _ a b b b _ _ _ _ _ _ s r
    (regular_full A order size a P U V x p ho hu hp)
    (regular_full B order size a P U V x p ho hu hp) hs hr
  refine qt_trans (product_left (conjugateTranspose (target C))
    (conjugateTranspose ((target A).mul (target B))) repeatedTrace a b (U*phi P) s s r
    (conjArgs b z) (conjArgs b v) (repeatedArgs P) ?_)
    (qt_trans h (qt_trans (QBody.qt_scale_eq _ (show Γ ⊢[PRAAx] ZT.eq (b*b) b by apply ZT.derive; simp [b,ZT.toZ_mul,ZT.toZ_ofNat]))
      (qt_trans (qt_scale_one _) (qt_symm (product_right repeatedTrace (target D)
        ((target (adjoint B order size)).mul (target (adjoint A order size))) a b (U*phi P) s r r
        (repeatedArgs P) z v ?_)))))
  · ipra_enter [hk] with [ht,ho,hu,hv,hp,hs] using [z,v,subst_conjArgs,frameArgs,subst_pairT,
      subst_inst2,phi,subst_productArgs]
    refine qt_trans (conjugate_transpose_at _ _ _ _ _)
      (qt_trans (qt_conjugate _ ?_) (qt_symm (conjugate_transpose_at _ _ _ _ _)))
    exact target_product_frame A B t order size other _ _ _ _ _ _ _ _ ht ho hu hv hp hk hs
  · ipra_enter [hk] with [ht,ho,hu,hv,hp,hr] using [z,v,frameArgs,subst_pairT,subst_inst2,phi,
      subst_productArgs]
    exact target_product_frame (adjoint B order size) (adjoint A order size) t order size other _ _ _ _ _ _ _ _ ht ho hu hv hp hk hr

#print axioms subst_repeatedArgs
#print axioms regular_full_at
#print axioms regular_full
#print axioms frame_product_adjoint

end LeanProofs.IPRA.Analysis.CyclotomicFrame
