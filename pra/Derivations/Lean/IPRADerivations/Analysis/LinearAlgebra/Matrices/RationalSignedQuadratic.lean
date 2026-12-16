import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignedEnergy
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedVariation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalWeightedMagnitude

/-! # A quadratic form bound using the mass of a signed column

Bounding each matrix entry in magnitude by a gives a times the
square of the sum of absolute coefficients, independent of the
number of zero entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalSignedEnergy

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode natCode_multiply subst_natCode)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open RationalMatrixAlgebra
open RationalFiniteSum (subst_term)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_commutative multiply_congr)
open RationalPositiveDefiniteInverse (quadForm)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive)
open SpreadRamifiedDifference (absolute absolute_at total subst_total)
open RationalSquaredBounds (within within_congr subst_within product scale_nonneg weighted_sum le_of_squares)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowBound (A i m a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    within (cell (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift a))

def entryBound (A m a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ rowBound (Syn.shift A) (var 0) (Syn.shift m) (Syn.shift a))

ipra_subst signedColumn [Syn.shift_subst,Syn.subst_shift,ZB.val,ZT.subst,subst_inst2]
ipra_subst rowBound [Syn.shift_subst,Syn.subst_shift]
ipra_subst entryBound [Syn.shift_subst,Syn.subst_shift]

theorem entry_at {H m a i j : PTm n} (bound : Γ ⊢[PRAAx] entryBound H m a)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] within (cell H i j) a := by
  have row : Γ ⊢[PRAAx] rowBound H i m a := by
    ipra_elim bound at i with [hi] using [entryBound,subst_rowBound]
  ipra_elim row at j with [hj] using [rowBound,subst_within,subst_cell]

theorem signed_within (u : ZT n) :
    Γ ⊢[PRAAx] within (normalize u one) (natCode (zabs u)) :=
  rationalLE_congr (signed_square u).eqSymm (natCode_multiply _ _).eqSymm (reflexive _)

theorem row_product (b : ZB) (A V m x a : PTm n)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (bound : Γ ⊢[PRAAx] rowBound A zero m a)
    (signed : Γ ⊢[PRAAx] signedColumn b V m x) :
    Γ ⊢[PRAAx] within (cell (matMul A V one m one) zero zero)
      (multiply a (natCode (total b m x))) := by
  have pos : Γ ⊢[PRAAx] lt zero one := le_refl one
  refine within_congr (matMul_cell _ _ _ _ _ _ _ pos pos).eqSymm (.eqRefl _)
    (weighted_sum columnBody (absolute b) m (columnData V (entry A zero) zero) x a ha ?_)
  ipra_enter [hi] using [subst_term,subst_columnData,subst_entry,subst_natCode,subst_multiply,subst_within]
  ipra_scope i sh Δ shifting [A,V,m,x]
  have v := signed.allOpen.wk.impE hi
  have h := bound.allOpen.wk.impE hi
  simp only [Syn.shift,PTm.subst_zero] at h
  rw [absolute_at]
  exact within_congr ((column_body_at _ _ _ _).eqTrans (multiply_congr (.eqRefl _) v)).eqSymm
    (.eqRefl _) (product h (signed_within _))

private theorem left_bound (b : ZB) (H V m x a j : PTm n)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (bound : Γ ⊢[PRAAx] entryBound H m a)
    (signed : Γ ⊢[PRAAx] signedColumn b V m x)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] within (cell (matMul (transpose V m one) H one m m) zero j)
      (multiply a (natCode (total b m x))) := by
  have pos : Γ ⊢[PRAAx] lt zero one := le_refl one
  refine within_congr (matMul_cell _ _ _ _ _ _ _ pos hj).eqSymm (.eqRefl _)
    (weighted_sum columnBody (absolute b) m (columnData H (entry (transpose V m one) zero) j) x a ha ?_)
  ipra_enter [hi] with [hj,bound] using
    [subst_entryBound,subst_term,subst_columnData,subst_entry,subst_transpose,subst_natCode,subst_multiply,subst_within]
  ipra_scope i sh Δ shifting [H,V,m,j]
  have h := entry_at bound hi hj
  have tr := transpose_lookup V' m' one zero i (le_refl one) hi
  have v := tr.eqTrans (signed.allOpen.wk.impE hi)
  rw [absolute_at]
  refine within_congr ((column_body_at _ _ _ _).eqTrans
    ((multiply_congr v (.eqRefl _)).eqTrans (multiply_commutative _ _))).eqSymm (.eqRefl _)
    (product h (signed_within _))

theorem signed_quadratic (b : ZB) (H V m x a : PTm n)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (bound : Γ ⊢[PRAAx] entryBound H m a)
    (signed : Γ ⊢[PRAAx] signedColumn b V m x) :
    let t := natCode (total b m x)
    Γ ⊢[PRAAx] rationalLE (quadForm H V m) (multiply (multiply a t) t) := by
  intro t
  let U := transpose V m one
  apply le_of_squares (scale_nonneg (scale_nonneg ha _) _)
  refine row_product b (matMul U H one m m) V m x _ (scale_nonneg ha _) ?_ signed
  unfold rowBound U
  ipra_enter [hj] with [ha,bound,signed] using [subst_entryBound,subst_rationalLE,subst_scalarZero,
    subst_within,subst_multiply,subst_matMul,subst_transpose,subst_cell,subst_natCode,subst_total,
    subst_signedColumn]
  ipra_scope j sh Δ shifting [H,V,m,x,a]
  exact left_bound b H' V' m' x' a' j ha bound signed hj

#print axioms signed_quadratic

end LeanProofs.IPRA.Analysis.RationalSignedEnergy
