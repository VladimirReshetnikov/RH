import IPRADerivations.Algebra.QuadraticScaledAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicOperatorTiles
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTileCommutation

/-! # Adjoint of the two-sided frame operator on a pair of slots

Taking the adjoint reverses the two factors of the product on
a tile. The two regular actions commute, so their reverse product
is a tile of the operator built from the reverse frames. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (qt_symm qt_trans qt_scale tile tileArgs mulArgs mul_at product conjugateTranspose
    conjArgs product_left product_right scaledAdjoint scaled_adjoint_mul_at
    subst_conjArgs subst_mulArgs slotArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem operator_reverse_tile (R D : QBody) (T P U V x p i j r s h k : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V)
    (hs : Γ ⊢[PRAAx] lt s V) (hh : Γ ⊢[PRAAx] lt h (phi P)) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      ((tile (operator R D)).cell h k (tileArgs (phi P) (r*V+s) (i*V+j)
        (pairT p (operatorArgs T P U V x))))
      (((tile (target D)).mul (tile (target R))).cell h k
        (mulArgs (-ZT.ofNat T) (ZT.ofNat one) (phi P)
          (tileArgs (phi P) j s (pairT p (frameArgs P V U x)))
          (tileArgs (phi P) r i (pairT p (frameArgs P U V x))))) :=
  qt_trans (operator_tile R D T P U V x p r s h i j k hp hs hh hi hj hk)
    (qt_trans (mul_at _ _ _ _ _ _ _ _ _) (qt_trans
      (target_commute R D (-ZT.ofNat T) (ZT.ofNat one) P U V x p r i j s h k hp hh hk)
      (qt_symm (mul_at _ _ _ _ _ _ _ _ _))))

theorem operator_adjoint (R A B D G : QBody) (e f : ZT n) (T P U V x p g i j r s h k : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V)
    (hr : Γ ⊢[PRAAx] lt r U) (hs : Γ ⊢[PRAAx] lt s V)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hk : Γ ⊢[PRAAx] lt k (phi P))
    (ha : Γ ⊢[PRAAx] scaledAdjoint (tile (target A)) (tile (target R)) G
      (-ZT.ofNat T) (ZT.ofNat one) e (phi P)
      (tileArgs (phi P) i r (pairT p (frameArgs P U V x)))
      (tileArgs (phi P) r i (pairT p (frameArgs P U V x))) g)
    (hb : Γ ⊢[PRAAx] scaledAdjoint (tile (target B)) (tile (target D)) G
      (-ZT.ofNat T) (ZT.ofNat one) f (phi P)
      (tileArgs (phi P) s j (pairT p (frameArgs P V U x)))
      (tileArgs (phi P) j s (pairT p (frameArgs P V U x))) g) :
    let z := pairT p (operatorArgs T P U V x)
    let b : ZT n := ZT.ofNat one
    Γ ⊢[PRAAx] QT.eqFm
      (product (tile (conjugateTranspose (operator A B))) G (-ZT.ofNat T) b (phi P)
        h k (tileArgs (phi P) (r*V+s) (i*V+j) (conjArgs b z)) g)
      (scale (e*f) (product G (tile (operator R D)) (-ZT.ofNat T) b (phi P)
        h k g (tileArgs (phi P) (r*V+s) (i*V+j) z))) := by
  intro z b
  let a := -ZT.ofNat T
  let m := phi P
  let v := pairT p (frameArgs P U V x)
  let w := pairT p (frameArgs P V U x)
  let u := mulArgs a b m (tileArgs m i r v) (tileArgs m s j w)
  let y := mulArgs a b m (tileArgs m j s w) (tileArgs m r i v)
  have t := scaled_adjoint_mul_at _ _ _ _ G a b e f m _ _ _ _ g h k ha hb hh hk
  refine qt_trans (product_left _ (conjugateTranspose ((tile (target A)).mul (tile (target B))))
    G a b m h h k _ (conjArgs b u) g ?_)
    (qt_trans t (qt_scale _ (qt_symm (product_right G _ ((tile (target D)).mul (tile (target R)))
      a b m h k k g _ y ?_))))
  · ipra_enter [hl] with [hp,hj,hr,hs,hh] using [z,u,v,w,m,a,b,operatorArgs,slotArgs,frameArgs,
      tileArgs,subst_mulArgs,subst_conjArgs,subst_pairT,phi,ZT.subst_neg,ZT.subst_ofNat]
    ipra_scope l sh Δ
    exact operator_tile_adjoint A B (sh T) (sh P) (sh U) (sh V) (sh x) (sh p)
      (sh i) (sh j) l (sh r) (sh s) (sh h) hp hj hl hr hs hh
  · ipra_enter [hl] with [hp,hi,hj,hs,hk] using [z,y,v,w,m,a,b,operatorArgs,slotArgs,frameArgs,
      tileArgs,subst_mulArgs,subst_pairT,phi,ZT.subst_neg,ZT.subst_ofNat]
    ipra_scope l sh Δ
    exact operator_reverse_tile R D (sh T) (sh P) (sh U) (sh V) (sh x) (sh p)
      (sh i) (sh j) (sh r) (sh s) l (sh k) hp hi hj hs hl hk

#print axioms operator_reverse_tile
#print axioms operator_adjoint

end LeanProofs.IPRA.Analysis.CyclotomicFrame
