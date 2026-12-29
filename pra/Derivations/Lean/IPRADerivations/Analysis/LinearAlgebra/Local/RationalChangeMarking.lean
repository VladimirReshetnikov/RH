import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePatch
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose

/-! # Changing an operator and a form while preserving the marking

Multiplication on either side by integral matrices congruent to the
identity preserves the given precision. This applies to the conjugated
action and the pulled-back form at each prime away from the patch. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matSub)
open RationalMatrixTranspose (integralRect_transpose transpose_identityMat)
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q s D m r A B P Q : PTm n}

namespace RationalMatrixValuation

theorem bound_transpose {t : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] bound p A m r t) :
    Γ ⊢[PRAAx] bound p (transpose A m r) r m t := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,ha] using [subst_prime,subst_bound,subst_cell,subst_transpose,subst_atLeast]
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hi hj))
    (cell_bound ha hj hi)

theorem transposeAt (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] modAt p s A B m r) :
    Γ ⊢[PRAAx] modAt p s (transpose A m r) (transpose B m r) r m :=
  of_equal hp (matEq_symm (transpose_matSub A B m r)) (bound_transpose hp h)

theorem marked_product (hp : Γ ⊢[PRAAx] prime p)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ia : Γ ⊢[PRAAx] integralRect p A m r)
    (iq : Γ ⊢[PRAAx] integralRect p Q r r)
    (lp : Γ ⊢[PRAAx] modAt p s P (identityMat m) m m)
    (lq : Γ ⊢[PRAAx] modAt p s Q (identityMat r) r r) :
    let X := matMul (matMul P A m m r) Q m r r
    Γ ⊢[PRAAx] integralRect p X m r ⋏ modAt p s X A m r := by
  have pa := integralRect_matMul _ _ _ _ _ _ hp ip ia
  have l := congrAt hp (rightAt hp lp ia) (matEq_refl _ _ _) (matMul_id_left _ _ _)
  have h := congrAt hp (leftAt hp pa lq) (matEq_refl _ _ _) (matMul_id_right _ _ _)
  exact .andI (integralRect_matMul _ _ _ _ _ _ hp pa iq) (transAt hp h l)

theorem marked_pullback (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (iq : Γ ⊢[PRAAx] integralRect p Q m m)
    (lq : Γ ⊢[PRAAx] modAt p s Q (identityMat m) m m) :
    let X := matMul (matMul (transpose Q m m) A m m m) Q m m m
    Γ ⊢[PRAAx] integralRect p X m m ⋏ modAt p s X A m m :=
  marked_product hp (integralRect_transpose _ _ _ _ iq) ia iq
    (congrAt hp (transposeAt hp lq) (matEq_refl _ _ _) (transpose_identityMat m)) lq

#print axioms bound_transpose
#print axioms transposeAt
#print axioms marked_product
#print axioms marked_pullback

end RationalMatrixValuation

namespace RationalSlicedFrame

open RationalMatrixValuation (modAt marked_product marked_pullback)

theorem patchMove_action_away (a k X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] prime q) (ne : Γ ⊢[PRAAx] neg (q ≐ p))
    (hd : Γ ⊢[PRAAx] dvd (pw q s) D) (ia : Γ ⊢[PRAAx] integralRect q A m m) :
    let Y := movedAction A (patchMove p a k D X m) m
    Γ ⊢[PRAAx] integralRect q Y m m ⋏ modAt q s Y A m m := by
  ipra_obtain ⟨ic,is,hc,hs⟩ := patchMove_away a k X m hp hq ne hd
  exact marked_product hq is ia ic hs hc

theorem patchMove_form_away (a k X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] prime q) (ne : Γ ⊢[PRAAx] neg (q ≐ p))
    (hd : Γ ⊢[PRAAx] dvd (pw q s) D) (ia : Γ ⊢[PRAAx] integralRect q A m m) :
    let V := complement (patchMove p a k D X m) m
    let Y := matMul (matMul (transpose V m m) A m m m) V m m m
    Γ ⊢[PRAAx] integralRect q Y m m ⋏ modAt q s Y A m m := by
  ipra_obtain ⟨ic,_,hc,_⟩ := patchMove_away a k X m hp hq ne hd
  exact marked_pullback hq ia ic hc

#print axioms patchMove_action_away
#print axioms patchMove_form_away

end RationalSlicedFrame

end LeanProofs.IPRA.Analysis
