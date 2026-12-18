import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialSystemIdentity
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDual

/-! # Compute polynomial duals by rational elimination

Full column rank of the rational coefficient system suffices. Read
the rows of its left inverse indexed by the constant slots of the
output blocks, and assemble the input blocks into polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialSystem

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianIdentityRemainder (identityMod line condition subst_condition)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalMonicReduction (constant subst_constant remainder_succ)
open RationalFullRankSolver (fullColumns subst_fullColumns leftInverse left_cell subst_leftInverse)
open RationalGaussianEmbedding (embed_equal)
open RationalMonicConstantRows (stored coincides)
open RationalMonicExactEmbeddingCap (polynomial subst_polynomial)
open RationalMonicResidues (image subst_image image_congr)
open RationalPolynomialDeterminantTermsGaussianEmbedding (table_cell)
open RationalPolynomialDot (dot subst_dot)
open RationalPolynomialDual (dual product subst_product)
open RationalPolynomialGram (lookup)
open RationalResidueCoordinates (read)
open RationalScalarRows (rows subst_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F Q d b k m a j i : PTm n}

def regular (F m Q d b k : PTm n) := fullColumns (system F m Q d b k) (b*succ d) (k*m)

def weights (F m Q d b k : PTm n) := leftInverse (system F m Q d b k) (b*succ d) (k*m)

def solve (F m Q d b k : PTm n) := assemble (weights F m Q d b k) m d b k

ipra_subst regular [subst_fullColumns,subst_system]
ipra_subst weights [subst_leftInverse,subst_system]
ipra_subst solve [subst_assemble,subst_weights]

theorem solution_coordinate (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] regular F m Q d b k)
    (ha : Γ ⊢[PRAAx] lt a k) (hj : Γ ⊢[PRAAx] lt j k) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (image (rows F m) m (dot (solve F m Q d b k) Q d a j b) (d+d)) i ≐
      entry (constant (delta a j) m) i := by
  have l := left_cell (system F m Q d b k) _ _ _ _ h (last_lt hm ha) (index_lt hj hi)
  have e := matrix_entry F (weights F m Q d b k) Q d b hm hi ha hj
  exact (read _ _ _ hm hi).eqSymm.eqTrans (e.eqTrans
    ((embed_equal _ _ l).eqTrans (identity_cell hm hi ha hj)))

theorem solution_dot (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] regular F m Q d b k)
    (ha : Γ ⊢[PRAAx] lt a k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] image (rows F m) m (dot (solve F m Q d b k) Q d a j b) (d+d) ≐
      constant (delta a j) m := by
  refine stored GaussianRationalPolynomialBuffers.addBody _ _ _ _ hm (remainder_succ _ _ _ _) ?_
  unfold coincides
  ipra_enter [hi] with [hm,h,ha,hj] using
    [subst_regular,subst_image,subst_rows,subst_dot,subst_solve,subst_constant,subst_delta]
  exact solution_coordinate hm h ha hj hi

theorem solution_entry (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] regular F m Q d b k)
    (ha : Γ ⊢[PRAAx] lt a k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] condition (polynomial (rows F m) m) m
      (product (solve F m Q d b k) Q d b k) (d+d) a j := by
  let P := solve F m Q d b k
  exact (RationalMonicResidues.congr (table_cell _ _ _ _ _ ha hj) (.eqRefl _)).eqTrans
    ((image_congr (lookup P Q d b k a j ha hj)).eqTrans (solution_dot hm h ha hj))

theorem dual_of_rank (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] regular F m Q d b k) :
    Γ ⊢[PRAAx] dual (polynomial (rows F m) m) m (solve F m Q d b k) Q d b k := by
  unfold dual identityMod line
  ipra_enter [ha,hj] with [hm,h] using
    [subst_regular,subst_polynomial,subst_rows,subst_product,subst_solve,subst_condition]
  exact solution_entry hm h ha hj

#print axioms solution_coordinate
#print axioms solution_dot
#print axioms solution_entry
#print axioms dual_of_rank

end LeanProofs.IPRA.Analysis.RationalPolynomialSystem
