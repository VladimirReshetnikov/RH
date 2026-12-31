import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInverseComposition

/-! # Inverse tests for products of polynomial frames

If R A and M N pass the two tests with factors e and f,
the polynomial pair R M and N A passes with factor e f.
No denominator is cancelled inside a residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.QBody (product product_congr selector congr_trans congr_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem composed_entry (R M N A : QBody) (t order size other : PTm 2)
    (T P U V x K p s j : PTm n) (e f : ZT n)
    (ht : Γ ⊢[PRAAx] inst2 t zero x ≐ T) (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 other zero x ≐ V)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j U)
    (hr : Γ ⊢[PRAAx] inverseColumns R A (-ZT.ofNat T) (ZT.ofNat one) e P U V x K p)
    (hm : Γ ⊢[PRAAx] inverseColumns M N (-ZT.ofNat T) (ZT.ofNat one) f P U V x K p) :
    Γ ⊢[PRAAx] QBody.congr (product (target (frameProduct R M t order size other))
      (source (frameProduct N A t order size other)) (-ZT.ofNat T) (ZT.ofNat one)
      (U*phi P) s j (pairT p (frameArgs P U V x)) (pairT p (frameArgs P V U x)))
      (selector (e*f) (j*phi P+zero) s) K := by
  have h0 : Γ ⊢[PRAAx] lt (j*phi P+zero) (U*phi P) := Order.mul_add_lt_mul hj (phi_positive hp)
  have inv := inverse_pair_entry R M N A _ _ e f P U V x K p s _ hp hk hs h0 hr hm
  let z := productArgs T P U V p x
  refine congr_trans (congr_of_eq hk (product_congr _ _ _ _ _ _ _ s s j (j*phi P+zero)
    _ z _ z ?_ ?_)) (congr_trans inv (congr_of_eq hk (.andI ?_ (ZT.eq_refl _))))
  · ipra_enter [hi] with [ht,ho,hu,hv,hp,hs] using [z,subst_productArgs,subst_inst2,phi,
      frameArgs,subst_pairT]
    exact target_product_frame R M t order size other _ _ _ _ _ _ _ _ ht ho hu hv hp hs hi
  · ipra_enter [hi] with [ht,ho,hu,hv,hj] using [z,subst_productArgs,subst_inst2,phi,
      frameArgs,subst_pairT]
    exact source_product_frame N A t order size other _ _ _ _ _ _ _ _ ht ho hu hv hi hj
  · apply ZT.derive
    simp only [selector,ZT.toZ_mul,ZT.toZ_ofNat,natEq (eqb_comm (Γ := Γ) s (j*phi P+zero))]

theorem composed_inverse (R M N A : QBody) (t order size other : PTm 2)
    (T P U V x K p : PTm n) (e f : ZT n)
    (ht : Γ ⊢[PRAAx] inst2 t zero x ≐ T) (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 other zero x ≐ V)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] inverseColumns R A (-ZT.ofNat T) (ZT.ofNat one) e P U V x K p)
    (hm : Γ ⊢[PRAAx] inverseColumns M N (-ZT.ofNat T) (ZT.ofNat one) f P U V x K p) :
    Γ ⊢[PRAAx] inverseColumns (frameProduct R M t order size other)
      (frameProduct N A t order size other) (-ZT.ofNat T) (ZT.ofNat one) (e*f) P U V x K p := by
  unfold inverseColumns QBody.basisColumn
  ipra_enter [hj] with [ht,ho,hu,hv,hp,hk,hr,hm] using [frameArgs,phi,subst_pairT,subst_inst2,
    liftZ,ZT.subst_mul,ZT.subst_neg,ZT.subst_ofNat,subst_inverseColumns]
  ipra_enter [hs] with [ht,ho,hu,hv,hp,hk,hj,hr,hm] using [frameArgs,phi,subst_pairT,subst_inst2,
    liftZ,ZT.subst_mul,ZT.subst_neg,ZT.subst_ofNat,subst_inverseColumns]
  exact composed_entry R M N A t order size other _ _ _ _ _ _ _ _ _ _ _ ht ho hu hv hp hk hs hj hr hm

#print axioms composed_entry
#print axioms composed_inverse

end LeanProofs.IPRA.Analysis.CyclotomicFrame
