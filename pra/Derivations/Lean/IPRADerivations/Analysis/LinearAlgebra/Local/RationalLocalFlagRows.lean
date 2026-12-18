import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagBasis

/-! # One row from each of a family of operators

Choose row i of U·Gᵢ as row i of the combined operator. Integral
coefficients preserve a common clearing property. On a common
eigenbasis E, the entries of the combined product with E are
the corresponding entries of U·E scaled by the eigenvalues. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (subMat subMat_at subst_subMat)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalLocalDefect (matMul_subMat_cols)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_at)
open RationalMatrixAlgebra
open RationalRowSpanGaussianEmbedding (combination_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E U G m d i j S P : PTm n}

private def rowBody : PTm 2 :=
  let m := sndT (sndT (var 1))
  entry (matMul (fstT (var 1)) (entry (fstT (sndT (var 1))) (var 0)) m m m) (var 0)

def combine (U G m : PTm n) := sequence rowBody m (pairT U (pairT G m))

ipra_subst combine

theorem combine_row (U G : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (combine U G m) i ≐ entry (matMul U (entry G i) m m m) i := by
  refine (sequence_decode rowBody (x := pairT U (pairT G m)) hi).eqTrans ?_
  ipra_eval [rowBody,subst_matMul,subst_entry]

theorem combine_cell (U G j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (combine U G m) i j ≐ cell (matMul U (entry G i) m m m) i j := by
  unfold cell
  ipra_rw [combine_row U G hi] using [subst_entry]

theorem combine_apply (U G P : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (matMul (combine U G m) P m m d) i j ≐
      cell (matMul (matMul U (entry G i) m m m) P m m d) i j :=
  (matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((combination_congr (.eqRefl _) (.eqRefl _) (combine_row U G hi) (.eqRefl _)).eqTrans
      (matMul_cell _ _ _ _ _ _ _ hi hj).eqSymm)

def integralOperators (p G m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    integralRect (Syn.shift p) (entry (Syn.shift G) (var 0)) (Syn.shift m) (Syn.shift m))

ipra_subst integralOperators [subst_integralRect,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem integralOperators_at (h : Γ ⊢[PRAAx] integralOperators p G m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] integralRect p (entry G i) m m := by
  ipra_elim h at i with [hi] using [integralOperators,subst_integralRect,subst_entry]

theorem combine_integral (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] integralRect p U m m)
    (h : Γ ⊢[PRAAx] integralOperators p G m) :
    Γ ⊢[PRAAx] integralRect p (combine U G m) m m := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,hu,h] using [subst_prime,subst_integralRect,subst_integralOperators,
    subst_integral,subst_cell,subst_combine]
  have x := integralRect_matMul _ _ _ _ _ _ hp hu (integralOperators_at h hi)
  exact integral_congr (.eqRefl _) (combine_cell _ _ _ hi).eqSymm (integralRect_at x hi hj)

def commonImage (p G P m d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    integralRect (Syn.shift p) (matMul (entry (Syn.shift G) (var 0)) (Syn.shift P)
      (Syn.shift m) (Syn.shift m) (Syn.shift d)) (Syn.shift m) (Syn.shift d))

ipra_subst commonImage [subst_integralRect,subst_matMul,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem commonImage_at (h : Γ ⊢[PRAAx] commonImage p G P m d) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] integralRect p (matMul (entry G i) P m m d) m d := by
  ipra_elim h at i with [hi] using [commonImage,subst_integralRect,subst_matMul,subst_entry]

theorem combine_clears (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] integralRect p U m m)
    (h : Γ ⊢[PRAAx] commonImage p G P m d) :
    Γ ⊢[PRAAx] integralRect p (matMul (combine U G m) P m m d) m d := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,hu,h] using [subst_prime,subst_integralRect,subst_commonImage,
    subst_integral,subst_cell,subst_matMul,subst_combine]
  ipra_scope [i,j] _ Δ shifting [p,U,G,P,m,d]
  have x := integralRect_matMul _ _ _ _ _ _ hp hu (commonImage_at h hi)
  have y := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_assoc U' (entry G' i) P' m' m' m' d') x
  exact integral_congr (.eqRefl _) (combine_apply _ _ _ hi hj).eqSymm (integralRect_at y hi hj)

def onColumn (T E m j a : PTm n) :=
  matEq (matMul T (strip E j m) m m one) (scaleMat a (strip E j m) m one) m one

def eigenRows (G E S m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
    onColumn (entry (Syn.shift (Syn.shift G)) (var 1)) (Syn.shift (Syn.shift E))
      (Syn.shift (Syn.shift m)) (var 0) (cell (Syn.shift (Syn.shift S)) (var 1) (var 0))))

ipra_subst onColumn [subst_matEq,subst_scaleMat,subst_matMul,subst_strip]
ipra_subst eigenRows [subst_onColumn,subst_cell,subst_entry,Syn.shift_subst,Syn.subst_shift]

theorem eigenRows_at (h : Γ ⊢[PRAAx] eigenRows G E S m) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] onColumn (entry G i) E m j (cell S i j) := by
  have row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      onColumn (entry (Syn.shift G) (Syn.shift i)) (Syn.shift E)
        (Syn.shift m) (var 0) (cell (Syn.shift S) (Syn.shift i) (var 0))) := by
    ipra_elim h at i with [hi] using [eigenRows,subst_onColumn,subst_cell,subst_entry,
      LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift']
  ipra_elim row at j with [hj] using [subst_onColumn,subst_cell,subst_entry]

private theorem read_strip (U E : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul U (strip E j m) m m one) i zero)
      (cell (matMul U E m m m) i j) := by
  have w : Γ ⊢[PRAAx] le (j+one) m := by ipra_le! with [hj] using [lt]
  have h₀ : Γ ⊢[PRAAx] lt zero one := le_refl _
  refine rationalEq_trans (matEq_at (matMul_subMat_cols U E m m j one _ w) hi h₀) ?_
  exact rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hi h₀).eqTrans
    (cell_congr (.eqRefl _) (zero_add _) (add_zero _)))

theorem eigen_cell (U : PTm n) (h : Γ ⊢[PRAAx] eigenRows G E S m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (combine U G m) E m m m) i j)
      (multiply (cell S i j) (cell (matMul U E m m m) i j)) := by
  have eq := matEq_trans (matMul_assoc U (entry G i) (strip E j m) m m m one)
    (matEq_trans (matMul_congr_right U _ _ _ (eigenRows_at h hi hj)) (scaleMat_mul_left _ _ _ _ _ _))
  have h₀ : Γ ⊢[PRAAx] lt zero one := le_refl _
  refine rationalEq_trans (rationalEq_of_eq (combine_apply U G E hi hj)) ?_
  refine rationalEq_trans (rationalEq_symm (read_strip _ _ hi hj)) ?_
  refine rationalEq_trans (matEq_at eq hi h₀) ?_
  refine rationalEq_trans (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ hi h₀)) ?_
  exact rationalEq_of_eq (RationalDivision.multiply_rationalEq_congr (RationalDivision.rationalEq_refl _) (read_strip U E hi hj))

#print axioms combine_clears
#print axioms eigen_cell

end LeanProofs.IPRA.Analysis.RationalLocalFlag
