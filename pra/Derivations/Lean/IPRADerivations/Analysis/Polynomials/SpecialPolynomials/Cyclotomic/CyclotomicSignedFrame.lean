import IPRADerivations.Algebra.QuadraticProductScale
import IPRADerivations.Algebra.QuadraticSignedColumns
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameTests

/-! # From a signed Gram identity to a polynomial inverse

Signing a column of the second polynomial matrix signs the
corresponding column of the product. When the product is a
multiple of the signature matrix, the two signs cancel and
leave a multiple of the identity at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftZ)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (qt_trans product_scale_right signedColumns signed_columns_at signs sign_at basisColumn
    subst_basisColumn congr_trans congr_of_eq congr_scale selector_sign)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_signed (σ : ZB) (A : QBody) (size : PTm 2) (P U V p x j s : PTm n)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hj : Γ ⊢[PRAAx] lt j U)
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) :
    let w := pairT p (frameArgs P V U x)
    Γ ⊢[PRAAx] QT.eqFm ((source (signedColumns σ A size)).cell s j w)
      (scale (σ.val j x) ((source A).cell s j w)) := by
  intro w
  have d := ZB.rowMajor_index U (phi P) s hs
  have h (B : QBody) := qt_trans (Γ := Γ) ((source B).cell_congr w d.andE₂.andE₂ (.eqRefl j))
    (source_at B P V U x p _ _ _ d.andE₂.andE₁)
  have e := signed_columns_at σ A size U p x (quo s (phi P)) j (rem s (phi P)) hu hj
  refine qt_trans (h _) (qt_trans e (.andI ?_ ?_))
  · ipra_zlc [scale] ZT.toZ Γ (-(σ.val j x)) * (h A).andE₁
  · ipra_zlc [scale] ZT.toZ Γ (-(σ.val j x)) * (h A).andE₂

def signedProduct (wgt : ZB) (R A : QBody) (a b e : ZT n) (P U V x K p : PTm n) :=
  let z := pairT p (frameArgs P U V x)
  let w := pairT p (frameArgs P V U x)
  Fm.all (lt (var 0) (Syn.shift U) ⟶
    basisColumn (target R) (source A) (liftZ a) (liftZ b) (wgt.val (var 0) (Syn.shift x) * liftZ e)
      (Syn.shift K) (Syn.shift (U*phi P)) (var 0) (var 0*Syn.shift (phi P)+zero) (Syn.shift z) (Syn.shift w))

ipra_subst signedProduct [subst_basisColumn,frameArgs,subst_pairT,phi,liftZ,ZT.subst_up_shift,
  ZT.subst_mul,ZB.subst_val]

theorem signed_column (σ : ZB) (R A : QBody) (size : PTm 2) (a b e : ZT n)
    (P U V x K p j : PTm n) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hk : Γ ⊢[PRAAx] le one K) (hj : Γ ⊢[PRAAx] lt j U)
    (hs : Γ ⊢[PRAAx] ZT.eq (σ.val j x * σ.val j x) (ZT.ofNat one))
    (g : Γ ⊢[PRAAx] basisColumn (target R) (source A) a b (σ.val j x * e) K
      (U*phi P) j (j*phi P+zero) (pairT p (frameArgs P U V x)) (pairT p (frameArgs P V U x))) :
    Γ ⊢[PRAAx] basisColumn (target R) (source (signedColumns σ A size)) a b e K
      (U*phi P) j (j*phi P+zero) (pairT p (frameArgs P U V x)) (pairT p (frameArgs P V U x)) := by
  unfold basisColumn
  ipra_enter [_hi] with [hu,hk,hj,hs] using [frameArgs,subst_pairT,phi,subst_inst2,
    ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val]
  ipra_scope i sh Δ
  have c := product_scale_right (Γ := Δ) (target R) (source (signedColumns σ A size)) (source A)
    (liftZ a) (liftZ b) (σ.val (sh j) (sh x)) (sh U*phi (sh P)) i (sh j)
    (pairT (sh p) (frameArgs (sh P) (sh U) (sh V) (sh x)))
    (pairT (sh p) (frameArgs (sh P) (sh V) (sh U) (sh x)))
    (pairT (sh p) (frameArgs (sh P) (sh V) (sh U) (sh x))) (by
      ipra_enter [ht] with [hu,hj] using [frameArgs,subst_pairT,phi,subst_inst2,liftZ,ZB.subst_val]
      exact source_signed σ A size _ _ _ _ _ _ _ hu hj ht)
  have u := g.allImpOpen
  simp only [Syn.shift,PTm.subst_mul,PTm.subst_add,frameArgs,subst_pairT,phi,subst_ap2,
    liftZ,ZT.subst_mul,ZB.subst_val,PTm.subst_zero] at u
  exact congr_trans (congr_of_eq hk c) (congr_trans (congr_scale _ hk u)
    (congr_of_eq hk (selector_sign _ (liftZ e) _ _ hs)))

theorem signed_inverse (σ : ZB) (R A : QBody) (size : PTm 2) (a b e : ZT n)
    (P U V x K p : PTm n) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hk : Γ ⊢[PRAAx] le one K) (hs : Γ ⊢[PRAAx] signs σ U x)
    (g : Γ ⊢[PRAAx] signedProduct σ R A a b e P U V x K p) :
    Γ ⊢[PRAAx] inverseColumns R (signedColumns σ A size) a b e P U V x K p := by
  unfold inverseColumns
  ipra_enter [hj] with [hu,hk,hs] using [frameArgs,subst_pairT,phi,subst_inst2,QBody.subst_signs]
  have u := g.allImpOpen
  simp only [Syn.shift,PTm.subst_mul,frameArgs,subst_pairT,phi,subst_ap2] at u
  exact signed_column σ R A size _ _ _ _ _ _ _ _ _ _ hu hk hj (sign_at σ _ _ _ hs hj) u

#print axioms source_signed
#print axioms signed_column
#print axioms signed_inverse

end LeanProofs.IPRA.Analysis.CyclotomicFrame
