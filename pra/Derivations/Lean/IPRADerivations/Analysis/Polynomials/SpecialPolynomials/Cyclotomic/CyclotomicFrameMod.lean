import IPRADerivations.Algebra.QuadraticTileMod
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicAdjointMod
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameProduct

/-! # Congruence of adjoints and products of cyclotomic frames

Two parameter codes can differ even when they encode the same order,
dimensions and residues. The adjoint acts on coefficient rows and the
product acts on the represented matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody (rectMod subst_rectMod congr_of_eq congr_trans congr_symm qt_trans
  mul_at product_rect_mod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem adjoint_rect_mod (A B : QBody) (order size : PTm 2) (P U x y p q K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (ho' : Γ ⊢[PRAAx] inst2 order zero y ≐ P) (hu' : Γ ⊢[PRAAx] inst2 size zero y ≐ U)
    (e : Γ ⊢[PRAAx] rectMod A B K (U*U) (phi P) (pairT p x) (pairT q y)) :
    Γ ⊢[PRAAx] rectMod (adjoint A order size) (adjoint B order size) K (U*U) (phi P)
      (pairT p x) (pairT q y) := by
  unfold rectMod
  ipra_enter [hs,_hh] with [hk,ho,hu,ho',hu',e] using [subst_inst2,subst_rectMod,subst_pairT,phi]
  ipra_scope [s,h] sh Δ shifting [U]
  have d := ZB.rowMajor_index U' U' s hs
  exact congr_trans (congr_of_eq hk
    ((adjoint A order size).cell_congr _ d.andE₂.andE₂ (.eqRefl h))) (congr_trans
      (adjoint_mod A B order size _ _ _ _ _ _ _ _ _ _ hk ho hu ho' hu' d.andE₁ d.andE₂.andE₁ e)
      (congr_symm (congr_of_eq hk
        ((adjoint B order size).cell_congr _ d.andE₂.andE₂ (.eqRefl h)))))

theorem target_product_mod (A B C D : QBody) (t order size other : PTm 2)
    (T P U V x y p q K : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (ht : Γ ⊢[PRAAx] inst2 t zero x ≐ T) (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 other zero x ≐ V)
    (ht' : Γ ⊢[PRAAx] inst2 t zero y ≐ T) (ho' : Γ ⊢[PRAAx] inst2 order zero y ≐ P)
    (hu' : Γ ⊢[PRAAx] inst2 size zero y ≐ U) (hv' : Γ ⊢[PRAAx] inst2 other zero y ≐ V)
    (l : Γ ⊢[PRAAx] rectMod (target A) (target B) K (U*phi P) (U*phi P)
      (pairT p (frameArgs P U V x)) (pairT q (frameArgs P U V y)))
    (r : Γ ⊢[PRAAx] rectMod (target C) (target D) K (U*phi P) (U*phi P)
      (pairT p (frameArgs P U V x)) (pairT q (frameArgs P U V y))) :
    Γ ⊢[PRAAx] rectMod (target (frameProduct A C t order size other))
      (target (frameProduct B D t order size other)) K (U*phi P) (U*phi P)
      (pairT p (frameArgs P U V x)) (pairT q (frameArgs P U V y)) := by
  unfold rectMod
  ipra_enter [hi,hj] with [hP,hk,ht,ho,hu,hv,ht',ho',hu',hv',l,r] using
    [subst_inst2,subst_rectMod,subst_pairT,frameArgs,phi]
  ipra_scope [i,j] sh Δ shifting [T,P,U,V,x,y,p,q]
  have a := qt_trans (target_product_frame A C t order size other T' P' U' V' p' x' i j
    ht ho hu hv hP hi hj) (mul_at (target A) (target C) (-ZT.ofNat T') (ZT.ofNat one)
      (U'*phi P') i j (pairT p' (frameArgs P' U' V' x')) (pairT p' (frameArgs P' U' V' x')))
  have b := qt_trans (target_product_frame B D t order size other T' P' U' V' q' y' i j
    ht' ho' hu' hv' hP hi hj) (mul_at (target B) (target D) (-ZT.ofNat T') (ZT.ofNat one)
      (U'*phi P') i j (pairT q' (frameArgs P' U' V' y')) (pairT q' (frameArgs P' U' V' y')))
  exact congr_trans (congr_of_eq hk a)
    (congr_trans (product_rect_mod _ _ hk l r hi hj) (congr_symm (congr_of_eq hk b)))

#print axioms adjoint_rect_mod
#print axioms target_product_mod

end LeanProofs.IPRA.Analysis.CyclotomicFrame
