import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTwoPrimeBorders

/-! # Right multiplication through two successive borders

The first border is stored as a point code. The second is taken
after multiplication by an arbitrary point on the left. Right
multiplication commutes with both steps when the multiplier is
extended by the same identity blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockMatrices (blockDiagMat blockDiagMat_mul)
open RationalBlockTriangular (matEq_blockDiagMat)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {L R T : PTm 2}
  {m D B C t u v p q U V h : PTm n}

theorem point_border_at (L : PTm 2) (p m r D t : PTm n) :
    Γ ⊢[PRAAx] matEq (point (borderRows L) p D (m+r) (borderArgs m r t))
      (blockDiagMat (point L p D m t) (identityMat r) m r) (m+r) (m+r) := by
  have e := border_code_at (Γ := Γ) L p m r D t
  dsimp only [borderCode] at e
  ipra_rw [← pointCode_point] at e using [subst_matEq]
  exact e

theorem point_product_border (V : PTm n)
    (prod : Γ ⊢[PRAAx] pointProduct L R T (U*h) D B C t u v) :
    Γ ⊢[PRAAx] pointProduct (borderRows L) (borderRows R) (borderRows T) ((U+V)*h) D B C
      (borderArgs (U*h) (V*h) t) (borderArgs (U*h) (V*h) u) (borderArgs (U*h) (V*h) v) := by
  have dim : Γ ⊢[PRAAx] (U+V)*h ≐ U*h+V*h := by ipra_ring
  ipra_rw [dim] using [subst_pointProduct]
  unfold pointProduct
  ipra_enter [hp] with [prod] using [subst_prime,subst_pointProduct,subst_point,subst_matEq,
    subst_matMul,subst_borderArgs]
  ipra_scope i _ _ shifting [U,V,h,D,B,C,t,u,v]
  let a := U'*h'
  let b := V'*h'
  exact matEq_trans (point_border_at T i a b C' v')
    (matEq_trans (matEq_blockDiagMat (point_product_at prod hp) (matEq_symm (matMul_id_left _ b b)))
      (matEq_symm (matEq_trans (matEq_matMul (point_border_at L i a b D' t')
        (point_border_at R i a b B' u')) (blockDiagMat_mul _ _ _ _ _ _))))

theorem point_product_codes (prod : Γ ⊢[PRAAx] pointProduct L R T m D B C t u v) :
    Γ ⊢[PRAAx] pointProduct codeRows R codeRows m D B C
      (sndT (pointCode L D t)) u (sndT (pointCode T C v)) := by
  unfold pointProduct
  ipra_enter [hp] with [prod] using [subst_prime,subst_pointProduct,subst_point,subst_matEq,
    subst_matMul,subst_sndT,subst_pointCode]
  ipra_scope _ _ _ shifting [m,D,C,t,v]
  have a := same_point_at (pointCode_at_cutoff L m' D' t') hp
  have b := same_point_at (pointCode_at_cutoff T m' C' v') hp
  ipra_rw [← a,← b] using [subst_matEq,subst_matMul]
  exact point_product_at prod hp

theorem point_product_left (P : PTm 2) (K x : PTm n)
    (prod : Γ ⊢[PRAAx] pointProduct L R T m D B C t u v) :
    Γ ⊢[PRAAx] pointProduct (productRows P L) R (productRows P T) m (K+D) B (K+C)
      (productArgs m K D x t) u (productArgs m K C x v) := by
  unfold pointProduct
  ipra_enter [hp] with [prod] using [subst_prime,subst_pointProduct,subst_point,subst_matEq,
    subst_matMul,subst_productArgs]
  ipra_scope _ _ _ shifting [m,K,D,C,x,t,v]
  have a := point_product_at (point_product_rows P L m' K' D' x' t') hp
  have b := point_product_at (point_product_rows P T m' K' C' x' v') hp
  exact matEq_trans b (matEq_trans (matMul_congr_right _ m' m' m' (point_product_at prod hp))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left _ m' m' m' (matEq_symm a))))

def extendTwice (U V h k : PTm n) :=
  borderArgs ((U+V)*h) (one*h) (borderArgs (U*h) (V*h) k)

ipra_subst extendTwice [subst_borderArgs]

theorem extend_twice_at (L : PTm 2) (p U V h D k : PTm n) :
    let m := (U+V)*h
    let r := (U+V+one)*h
    let A := blockDiagMat (point L p D (U*h) k) (identityMat (V*h)) (U*h) (V*h)
    Γ ⊢[PRAAx] matEq (point (borderRows (borderRows L)) p D r (extendTwice U V h k))
      (blockDiagMat A (identityMat (one*h)) m (one*h)) r r := by
  dsimp only [extendTwice]
  have inner : Γ ⊢[PRAAx] (U+V)*h ≐ U*h+V*h := by ipra_ring
  have outer : Γ ⊢[PRAAx] (U+V+one)*h ≐ (U+V)*h+one*h := by ipra_ring
  have a := point_border_at (Γ := Γ) L p (U*h) (V*h) D k
  ipra_rw [← inner] at a using [subst_matEq,subst_point]
  ipra_rw [outer] using [subst_matEq,subst_point]
  exact matEq_trans (point_border_at _ _ _ _ _ _) (matEq_blockDiagMat a (matEq_refl _ _ _))

theorem extend_twice_identity (V : PTm n)
    (unit : Γ ⊢[PRAAx] matEq (point L p D (U*h) t) (identityMat (U*h)) (U*h) (U*h)) :
    let m := (U+V+one)*h
    Γ ⊢[PRAAx] matEq (point (borderRows (borderRows L)) p D m (extendTwice U V h t))
      (identityMat m) m m := by
  have inner : Γ ⊢[PRAAx] (U+V)*h ≐ U*h+V*h := by ipra_ring
  have outer : Γ ⊢[PRAAx] (U+V+one)*h ≐ (U+V)*h+one*h := by ipra_ring
  have a := matEq_trans (matEq_blockDiagMat unit (matEq_refl _ _ _))
    (matEq_symm (matEq_identityMat_blockDiag (U*h) (V*h)))
  ipra_rw [← inner] at a using [subst_matEq,subst_identityMat]
  refine matEq_trans (extend_twice_at L p U V h D t) ?_
  ipra_rw [outer] using [subst_matEq,subst_identityMat]
  exact matEq_trans (matEq_blockDiagMat a (matEq_refl _ _ _))
    (matEq_symm (matEq_identityMat_blockDiag ((U+V)*h) (one*h)))

theorem two_prime_unit_product (m t k : PTm n) (pq : Γ ⊢[PRAAx] lt p q) :
    let P := productRows twoPrimeRows twoPrimeRows
    Γ ⊢[PRAAx] pointProduct P twoPrimeRows P m (q+q) q (q+q)
      (productArgs m q q t (twoPrimeUnit m p q)) k (productArgs m q q t k) := by
  dsimp only [pointProduct]
  ipra_enter [hp] with [pq] using [subst_prime,subst_point,subst_matEq,
    subst_matMul,subst_productArgs,subst_twoPrimeUnit]
  ipra_scope i _ _ shifting [m,t,k,p,q]
  have unit := matEq_of_eq (M := m') (N := m') (two_prime_identity_at i m' pq)
  have a := point_product_at (point_product_rows twoPrimeRows twoPrimeRows m' q' q' t'
    (twoPrimeUnit m' p' q')) hp
  have b := point_product_at (point_product_rows twoPrimeRows twoPrimeRows m' q' q' t' k') hp
  have e := matEq_trans a (matEq_trans (matMul_congr_right _ m' m' m' unit) (matMul_id_right _ m' m'))
  exact matEq_trans b (matMul_congr_left _ m' m' m' (matEq_symm e))

theorem two_prime_extension_product (R : PTm 2) (U V h B x t k : PTm n)
    (pq : Γ ⊢[PRAAx] lt p q) :
    let P := borderRows (productRows R codeRows)
    Γ ⊢[PRAAx] pointProduct P (borderRows (borderRows twoPrimeRows)) P ((U+V+one)*h)
      (B+(q+q)) q (B+(q+q))
      (twoPrimeExtension U V h B q x t (twoPrimeUnit (U*h) p q))
      (extendTwice U V h k) (twoPrimeExtension U V h B q x t k) := by
  have a := point_product_border V (two_prime_unit_product (U*h) t k pq)
  have b := point_product_left R B x (point_product_codes a)
  have e := point_product_border one b
  ipra_rw [one_mul _] at e using [subst_pointProduct,subst_borderArgs]
  dsimp only [extendTwice]
  ipra_rw [one_mul _] using [subst_pointProduct,subst_borderArgs]
  exact e

#print axioms point_border_at
#print axioms point_product_border
#print axioms point_product_codes
#print axioms point_product_left
#print axioms subst_extendTwice
#print axioms extend_twice_at
#print axioms extend_twice_identity
#print axioms two_prime_unit_product
#print axioms two_prime_extension_product

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
