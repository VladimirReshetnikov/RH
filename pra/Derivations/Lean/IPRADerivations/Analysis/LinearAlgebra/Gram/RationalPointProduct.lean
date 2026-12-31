import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointCodes

/-! # Pointwise products of finite-support rational isometries

Each factor extends by the identity beyond its own cutoff. Tabulate
through the sum of both cutoffs to represent the product everywhere. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {L R : PTm 2} {E a H U h D B t u : PTm n}

def productArgs (m D B t u : PTm n) := pairT m (pairT (pairT D t) (pairT B u))

ipra_subst productArgs [subst_pairT]

def productRows (L R : PTm 2) : PTm 2 :=
  let m := fstT (var 1)
  let x := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  matMul (point L (var 0) (fstT x) m (sndT x)) (point R (var 0) (fstT y) m (sndT y)) m m m

theorem product_at (L R : PTm 2) (p m D B t u : PTm n) :
    Γ ⊢[PRAAx] inst2 (productRows L R) p (productArgs m D B t u) ≐
      matMul (point L p D m t) (point R p B m u) m m m := by
  ipra_eval! [productRows,productArgs,subst_matMul,subst_point]

theorem product_isometric (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t)
    (g : Γ ⊢[PRAAx] isometricPoint R E a H U h B u) :
    Γ ⊢[PRAAx] isometricPoint (productRows L R) E a H U h (D+B) (productArgs (U*h) D B t u) := by
  unfold isometricPoint
  ipra_enter [_low,hp] with [alg,f,g] using [subst_prime,subst_isCommRatAlg,subst_isometry,
    subst_isometricPoint,subst_inst2,subst_productArgs]
  ipra_rw [product_at] using [subst_isometry]
  exact isometry_mul alg.andE₁ (isometric_at hp alg f) (isometric_at hp alg g)

def productCode (L R : PTm 2) (m D B t u : PTm n) :=
  pointCode (productRows L R) (D+B) (productArgs m D B t u)

ipra_subst productCode [subst_pointCode,subst_productArgs]

theorem product_code_at (L R : PTm 2) (p m D B t u : PTm n) :
    let i := productCode L R m D B t u
    Γ ⊢[PRAAx] matEq (point codeRows p (fstT i) m (sndT i))
      (matMul (point L p D m t) (point R p B m u) m m m) m m := by
  dsimp only [productCode]
  ipra_rw [← pointCode_point] using [subst_matEq]
  ipra_rcases lt_or_le (D+B) p as high | low
  · ipra_rw [point_gt _ _ _ _ _ high,point_gt L p D m t (lt_of_le_of_lt (le_add_right _ _) high),
      point_gt R p B m u (lt_of_le_of_lt (le_add_left _ _) high)] using [subst_matEq,subst_matMul]
    exact matEq_symm (matMul_id_left _ _ _)
  · ipra_rw [point_le _ _ _ _ _ low,product_at] using [subst_matEq]
    exact matEq_refl _ _ _

theorem product_code_isometric (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t)
    (g : Γ ⊢[PRAAx] isometricPoint R E a H U h B u) :
    let i := productCode L R (U*h) D B t u
    Γ ⊢[PRAAx] isometricPoint codeRows E a H U h (fstT i) (sndT i) :=
  (pointCode_isometric_iff (productRows L R) E a H U h _ _).iffMp (product_isometric alg f g)

#print axioms subst_productArgs
#print axioms product_at
#print axioms product_isometric
#print axioms subst_productCode
#print axioms product_code_at
#print axioms product_code_isometric

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
