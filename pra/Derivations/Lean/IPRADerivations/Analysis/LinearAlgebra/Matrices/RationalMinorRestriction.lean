import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMinorColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRamifiedBudget

/-! # A restriction from a least-valuation augmented minor

Select rows of the augmented matrix (A; p^e I), then transpose the
selected square matrix to get a restriction on columns. Its determinant
valuation is the length of the right kernel modulo p^e.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalDeterminantGramMatrix (determinant_transpose)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalLocalModuleLength (modLen)
open RationalLocalOptimalCarry (integralRect_transpose)
open RationalLocalSharpMinors (augMat sharpMinor_factor rightKerLattice sharpMinorMat subst_sharpMinorMat sharpMinor_attains
  integralRect_rowSelectMat integralRect_augMat)
open RationalMatrixAlgebra
open RationalPrimeValuation (congr_value nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A k s e β : PTm n}

def minorRestriction (p A k s e : PTm n) := transpose (sharpMinorMat p A k s e) s s

ipra_subst minorRestriction [subst_transpose,subst_sharpMinorMat]

theorem minor_integral (e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integralRect p A k s) :
    Γ ⊢[PRAAx] integralRect p (minorRestriction p A k s e) s s := by
  apply integralRect_transpose
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,ha] using [subst_prime,subst_integralRect,subst_integral,
    subst_cell,subst_sharpMinorMat]
  ipra_scope [i,j] sh Δ shifting [k,s,e]
  have pos : Δ ⊢[PRAAx] le one (k'+s') :=
    le_trans (lt_of_le_of_lt (zero_le _) hi) (le_add_left _ _)
  have aug := integralRect_augMat _ _ _ _ e' hp ha
  exact integralRect_at (integralRect_rowSelectMat _ _ _ _ _ pos aug) hi hj

theorem minor_value (e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integralRect p A k s) :
    let M := minorRestriction p A k s e
    Γ ⊢[PRAAx] nonzero (determinant M s) ⋏
      ZT.eq (value p (determinant M s)) (ZT.ofNat (modLen p (rightKerLattice p A k s e) s e)) := by
  intro M
  ipra_rcases sharpMinor_attains p A k s e hp ha as ⟨_,_,nz,_,price⟩
  have det := congr_value p _ _ hp nz (determinant_transpose _ _)
  exact .andI det.andE₁ (ZT.derive ((ZT.toZ_eq det.andE₂).trans (ZT.toZ_eq price)))

theorem priced_minor (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integralRect p A k s)
    (bound : Γ ⊢[PRAAx] le (modLen p (rightKerLattice p A k s e) s e) β) :
    Γ ⊢[PRAAx] pricedRestriction p (minorRestriction p A k s e) s β := by
  have det := minor_value e hp ha
  refine .andI (minor_integral e hp ha) (.andI det.andE₁ ?_)
  ipra_zle sl bound with -ZT.toZ_eq det.andE₂

/-- The lift can be tested on the image of the whole augmented matrix.
The selected columns inherit the same ramified mapping property. -/
theorem ramified_minor {H V F T m d f : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (test : Γ ⊢[PRAAx] onGenerated p H V F
      (transpose (augMat p A k s e) (k+s) s) T m s d f (k+s)) :
    Γ ⊢[PRAAx] onRamified p H V F (minorRestriction p A k s e) T m s d f := by
  have sel := sharpMinor_factor A k s e hp
  exact ramified_of_factor hp test sel.andE₁ sel.andE₂

#print axioms ramified_minor
#print axioms minor_value
#print axioms priced_minor

end LeanProofs.IPRA.Analysis.RationalCyclicAction
