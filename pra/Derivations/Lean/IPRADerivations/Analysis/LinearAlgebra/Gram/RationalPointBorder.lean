import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryDirectSum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices

/-! # Appending an identity block to a point

Each new coordinate over the algebra occupies h rational coordinates.
This construction preserves the finite support, even if the input
row program ceases to be isometric above the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat)
open RationalBlockTriangular (matEq_blockDiagMat)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {L R : PTm 2} {E a H U h D B t u : PTm n}

def borderArgs (m h t : PTm n) := pairT m (pairT h t)

ipra_subst borderArgs [subst_pairT]

def borderRows (L : PTm 2) : PTm 2 :=
  let m := fstT (var 1)
  let h := fstT (sndT (var 1))
  let t := sndT (sndT (var 1))
  blockDiagMat (inst2 L (var 0) t) (identityMat h) m h

theorem border_at (L : PTm 2) (p m h t : PTm n) :
    Γ ⊢[PRAAx] inst2 (borderRows L) p (borderArgs m h t) ≐
      blockDiagMat (inst2 L p t) (identityMat h) m h := by
  ipra_eval! [borderRows,borderArgs,subst_blockDiagMat,subst_identityMat,subst_inst2]

theorem border_isometric (V : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    Γ ⊢[PRAAx] isometricPoint (borderRows L) E a H (U+V) h D (borderArgs (U*h) (V*h) t) := by
  unfold isometricPoint
  ipra_enter [low,hp] with [alg,f] using [subst_prime,subst_isCommRatAlg,subst_isometry,
    subst_isometricPoint,subst_inst2,subst_borderArgs]
  ipra_rw [border_at] using [subst_isometry]
  apply isometry_border _ alg
  ipra_elim f at (var 0) with [low,hp] using [isometricPoint,subst_prime,subst_isometry,subst_inst2]

def borderCode (L : PTm 2) (m h D t : PTm n) :=
  pointCode (borderRows L) D (borderArgs m h t)

ipra_subst borderCode [subst_pointCode,subst_borderArgs]

theorem border_code_at (L : PTm 2) (p m h D t : PTm n) :
    let i := borderCode L m h D t
    Γ ⊢[PRAAx] matEq (point codeRows p (fstT i) (m+h) (sndT i))
      (blockDiagMat (point L p D m t) (identityMat h) m h) (m+h) (m+h) := by
  dsimp only [borderCode]
  ipra_rw [← pointCode_point] using [subst_matEq]
  ipra_rcases lt_or_le D p as high | low
  · ipra_rw [point_gt _ _ _ _ _ high,point_gt L p D m t high] using [subst_matEq,subst_blockDiagMat]
    exact matEq_identityMat_blockDiag m h
  · ipra_rw [point_le _ _ _ _ _ low,point_le L p D m t low,border_at]
      using [subst_matEq,subst_blockDiagMat]
    exact matEq_refl _ _ _

theorem border_code_isometric (V : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    let i := borderCode L (U*h) (V*h) D t
    Γ ⊢[PRAAx] isometricPoint codeRows E a H (U+V) h (fstT i) (sndT i) :=
  (pointCode_isometric_iff (borderRows L) E a H (U+V) h _ _).iffMp (border_isometric V alg f)

def borderProduct (L R : PTm 2) (m h D B t u : PTm n) :=
  borderCode (productRows L R) m h (D+B) (productArgs m D B t u)

ipra_subst borderProduct [subst_borderCode,subst_productArgs]

theorem border_product_at (L R : PTm 2) (p m h D B t u : PTm n) :
    let i := borderProduct L R m h D B t u
    Γ ⊢[PRAAx] matEq (point codeRows p (fstT i) (m+h) (sndT i))
      (blockDiagMat (matMul (point L p D m t) (point R p B m u) m m m) (identityMat h) m h)
      (m+h) (m+h) := by
  refine matEq_trans (border_code_at (productRows L R) p m h (D+B) (productArgs m D B t u))
    (matEq_blockDiagMat ?_ (matEq_refl _ _ _))
  have e := product_code_at (Γ := Γ) L R p m D B t u
  dsimp only [productCode] at e
  ipra_rw [← pointCode_point] at e using [subst_matEq]
  exact e

theorem border_product_isometric (V : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t)
    (g : Γ ⊢[PRAAx] isometricPoint R E a H U h B u) :
    let i := borderProduct L R (U*h) (V*h) D B t u
    Γ ⊢[PRAAx] isometricPoint codeRows E a H (U+V) h (fstT i) (sndT i) :=
  border_code_isometric V alg (product_isometric alg f g)

#print axioms subst_borderArgs
#print axioms border_at
#print axioms border_isometric
#print axioms subst_borderCode
#print axioms border_code_at
#print axioms border_code_isometric
#print axioms subst_borderProduct
#print axioms border_product_at
#print axioms border_product_isometric

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
