import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDiagonalFrame
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicScalarIdentity

/-! # The distinguished pair of cleared identity frames

A constant diagonal of weight c multiplied by its adjoint has weight
c², even when c and the modulus share factors. Read the two weights
from the last pair of the diagonal parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (qt_trans qt_symm product product_column_selector selector congr_of_eq basisColumn)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_product_entry (order size weight : PTm 2) (a b : ZT n)
    (P U V c x p s j : PTm n) (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hc : Γ ⊢[PRAAx] inst2 weight zero x ≐ c)
    (hp : Γ ⊢[PRAAx] le one P) (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j U) :
    let X := scalarIdentity size weight
    Γ ⊢[PRAAx] QT.eqFm (product (target X) (source (adjoint X order size)) a b (U*phi P) s j
      (pairT p (frameArgs P U V x)) (pairT p (frameArgs P V U x)))
      (selector (ZT.ofNat c * ZT.ofNat c) (j*phi P+zero) s) := by
  intro X
  have h0 : Γ ⊢[PRAAx] lt zero (phi P) := (CyclotomicTraceDerivative.basis P hp).andE₁
  refine qt_trans (product_column_selector _ _ a b (ZT.ofNat c) _ _ _ _ _ _
    (Order.mul_add_lt_mul hj h0) ?_) ?_
  · ipra_enter [hr] with [ho,hu,hc,hp,hj] using
      [frameArgs,phi,subst_pairT,subst_inst2,liftZ,ZT.subst_ofNat]
    exact scalar_adjoint_source order size weight _ _ _ _ _ _ _ _ ho hu hc hp hr hj
  have e := qt_trans (qt_symm (source_full X P V U x p s j hp hs))
    (scalar_source_at size weight P U V c x p s j hu hc hs hj)
  refine .andI ?_ ?_
  · ipra_zlc [scale,selector] ZT.toZ Γ (ZT.ofNat c) * e.andE₁
  · ipra_zlc [scale,selector] ZT.toZ Γ (ZT.ofNat c) * e.andE₂

theorem scalar_inverse (order size weight : PTm 2) (a b : ZT n) (P U V c x d p : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hc : Γ ⊢[PRAAx] inst2 weight zero x ≐ c) (hp : Γ ⊢[PRAAx] le one P)
    (hd : Γ ⊢[PRAAx] le one d) :
    let X := scalarIdentity size weight
    Γ ⊢[PRAAx] inverseColumns X (adjoint X order size) a b (ZT.ofNat c * ZT.ofNat c) P U V x d p := by
  intro X
  unfold inverseColumns basisColumn
  ipra_enter [hj,hs] with [ho,hu,hc,hp,hd] using
    [frameArgs,phi,subst_pairT,subst_inst2,liftZ,ZT.subst_mul,ZT.subst_ofNat]
  exact congr_of_eq hd (scalar_product_entry order size weight _ _ _ _ _ _ _ _ _ _ ho hu hc hp hs hj)

private def weights : PTm 2 := sndT (sndT (sndT (sndT (sndT (sndT (var 1))))))

def scalarLeft := scalarIdentity targetField (fstT weights)
def scalarRight := scalarIdentity sourceField (sndT weights)

theorem scalar_tests (T P U V a L H K d p : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] frameTests scalarLeft (adjoint scalarLeft orderField targetField)
      scalarRight (adjoint scalarRight orderField sourceField)
      (ZT.ofNat L * ZT.ofNat L) (ZT.ofNat H * ZT.ofNat H) T P U V
      (frameArgs P U V (diagonalArgs T a K (pairT L H))) d p := by
  let y := diagonalArgs T a K (pairT L H)
  let x := frameArgs P U V y
  have ho := order_field (Γ := Γ) P U V y
  refine .andI
    (scalar_inverse orderField targetField (fstT weights) _ _ P U V L x d p ho
      (target_field P U V y) ?_ hp hd)
    (scalar_inverse orderField sourceField (sndT weights) _ _ P V U H x d p ho
      (source_field P U V y) ?_ hp hd)
  · ipra_eval [x,y,weights,frameArgs,diagonalArgs]
  · ipra_eval [x,y,weights,frameArgs,diagonalArgs]

#print axioms scalar_product_entry
#print axioms scalar_inverse
#print axioms scalar_tests

end LeanProofs.IPRA.Analysis.CyclotomicFrame
