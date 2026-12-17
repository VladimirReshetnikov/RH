import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMinorFactors
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMeetFactors

/-! # The power of a modulus supplied by a block of congruent test rows

Present the lower rows as combinations of the upper rows plus a
multiple of the modulus. The resulting left factor is triangular,
even for a rectangular array of tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (blockLowerTri determinant_blockLowerTri matAdd)
open RationalBorderScale (border border_abs)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one subst_integerMatrix)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_multiply_congr
  rationalEq_refl multiply_one_left rationalEq_recode)
open RationalIntegralBlocks (integerRect integer_stack integer_hcat integer_vcat integer_identity
  integer_zero integer_border subst_integerRect)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

structure EntryCongruence (n : ℕ) where
  top : PTm n
  combination : PTm n
  quotient : PTm n

namespace EntryCongruence

variable {n : ℕ} {Γ : List (Fm PTm n)} {r f q e : PTm n}

def matrix (a : EntryCongruence n) (r f q : PTm n) :=
  blockLowerTri (identityMat r) a.combination (border q f) r f

def factor (a : EntryCongruence n) (r f q k : PTm n) : EntryFactor n :=
  ⟨a.matrix r f q, vcatMat a.top a.quotient r f k⟩

def check (a : EntryCongruence n) (x : Side n) (r f q : PTm n) :=
  let k := x.cut.q
  let Y := matAdd (matMul a.combination a.top f r k) (matMul (border q f) a.quotient f f k) f k
  integerRect a.top r k ⋏ integerRect a.combination f r ⋏ integerRect a.quotient f k ⋏
    matEq x.entries (vcatMat a.top Y r f k) (r+f) k

theorem index (a : EntryCongruence n) (q : PTm n)
    (ik : Γ ⊢[PRAAx] integerRect a.combination f r) :
    Γ ⊢[PRAAx] integerMatrix (a.matrix r f q) (r+f) ⋏
      magnitude (determinant (a.matrix r f q) (r+f)) ≐ pw q f := by
  have ib := integer_border (Γ := Γ) q f
  have iu : Γ ⊢[PRAAx] integerMatrix (a.matrix r f q) (r+f) :=
    integer_stack _ _ r f (integer_hcat (integer_identity r) (integer_zero r f))
      (integer_hcat ik ib)
  have scalar := abs_integer _ (determinant_denominator_one _ _ ib)
  have eq := natCode_inj (rationalEq_trans (rationalEq_symm scalar) (border_abs q f))
  refine .andI iu (Prf.eqTrans (RationalMeetFactors.magnitude_eq iu ib ?_) eq)
  refine rationalEq_trans (determinant_blockLowerTri _ _ _ r f)
    (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat r) (rationalEq_refl _)) ?_)
  exact rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _)

theorem check_factor (a : EntryCongruence n) (x : Side n) (dim : Γ ⊢[PRAAx] e ≐ r+f)
    (ok : Γ ⊢[PRAAx] a.check x r f q) :
    Γ ⊢[PRAAx] (a.factor r f q x.cut.q).check x e (pw q f) := by
  dsimp only [check] at ok
  ipra_rcases ok as ⟨ix,ik,iz,eq⟩
  have idx := a.index q ik
  unfold EntryFactor.check
  ipra_rw [dim] using [subst_integerMatrix,subst_integerRect,subst_matEq,subst_matMul,
    subst_magnitude,subst_determinant]
  refine .andI idx.andE₁ (.andI (integer_vcat ix iz) (.andI (matEq_trans eq ?_)
    (le_congr (.eqRefl _) idx.andE₂.eqSymm (le_refl _))))
  exact RationalMeetFactors.rows (matEq_refl _ _ _)

#print axioms index
#print axioms check_factor

end EntryCongruence

end LeanProofs.IPRA.Analysis.PairedDiscriminants
