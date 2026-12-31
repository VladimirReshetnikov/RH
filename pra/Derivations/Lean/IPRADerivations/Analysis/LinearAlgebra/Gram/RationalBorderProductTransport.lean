import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCancelCommonFrame

/-! # Adding an identity block after common multiplication

Use the product program at the sum of the support cutoffs. The last
identity block has one algebra coordinate. We keep the raw program
as well as its argument so that its point code is the actual test input. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 61000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric isCommRatAlg subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L R V : PTm 2}
  {m D B t u x p q N E a H U h Q J z γ : PTm n}

theorem pointCode_at_cutoff (L : PTm 2) (m D t : PTm n) :
    Γ ⊢[PRAAx] samePoint L codeRows m D D t (sndT (pointCode L D t)) := by
  have e := pointCode_same (Γ := Γ) L m D t
  ipra_rw [pointCode_fst] at e using [subst_samePoint]
  exact e

theorem marked_of_pointCode
    (f : Γ ⊢[PRAAx] markedSend codeRows V E a H U h D z γ
      (sndT (pointCode L D t)) (sndT (pointCode L D u))) :
    Γ ⊢[PRAAx] markedSend L V E a H U h D z γ t u :=
  same_point_accepts (F := .rows V) (same_point_symm (pointCode_at_cutoff L _ _ t))
    (same_point_symm (pointCode_at_cutoff L _ _ u)) f

def borderProductArgs (m h B D x t : PTm n) :=
  borderArgs m h (productArgs m B D x t)

ipra_subst borderProductArgs [subst_borderArgs,subst_productArgs]

theorem border_product_args_isometric (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (l : Γ ⊢[PRAAx] isometricPoint R E a H U h B x)
    (r : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    Γ ⊢[PRAAx] isometricPoint (borderRows (productRows R L)) E a H (U+one) h (B+D)
      (borderProductArgs (U*h) h B D x t) := by
  have g := border_isometric one alg (product_isometric alg l r)
  ipra_rw [one_mul _] at g using [subst_isometricPoint,subst_borderArgs]
  exact g

theorem marked_border_product (J' : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (l : Γ ⊢[PRAAx] isometricPoint R E a H U h B x)
    (r : Γ ⊢[PRAAx] isometricPoint L E a H U h D t)
    (f : Γ ⊢[PRAAx] markedSend L threeMarks E a H U h D
      (threeData p q N (U*h) h (blockMetric Q U h) J) (identityMat (U*h)) t u)
    (fn : Γ ⊢[PRAAx] matEq (changeAt L N (U*h) D (identityMat (U*h)) t u)
      (identityMat (U*h)) (U*h) (U*h)) :
    let m := (U+one)*h
    Γ ⊢[PRAAx] markedSend (borderRows (productRows R L)) threeMarks E a H (U+one) h (B+D)
      (threeData p q N m h (blockMetric Q (U+one) h) J') (identityMat m)
      (borderProductArgs (U*h) h B D x t) (borderProductArgs (U*h) h B D x u) := by
  have move := marked_product_left (valid_point l) (valid_point r) f
  have id := matEq_trans (change_cancel_common hn (valid_point l) (valid_point r)
    (point_product_rows R L _ _ _ x t) (point_product_rows R L _ _ _ x u)) fn
  have e := marked_border_at_cutoff one J' alg hp hq hn
    (valid_point (product_isometric alg l r)) move id
  ipra_rw [one_mul _] at e using [subst_markedSend,subst_sndT,subst_borderCode]
  exact marked_of_pointCode e

#print axioms pointCode_at_cutoff
#print axioms marked_of_pointCode
#print axioms subst_borderProductArgs
#print axioms border_product_args_isometric
#print axioms marked_border_product

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
