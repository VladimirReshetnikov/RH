import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalSquareProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalFullRowInverse
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantFullRank
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarCramerBound

/-! A computed right inverse is two-sided at full rank, and its
original columns obey the uniform Cramer radius of the identity data. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.Analysis.GaussianRationalSquareInverse

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct product_lookup scalarDot scalar_body_at subst_scalarData)
open GaussianRationalFullRowInverse (inverse subst_inverse inverse_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowElimination (shape)
open GaussianRationalSquareProduct (associative_at identity_left_at identity_right_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRightMapComposition (columnVector subst_columnVector column_vector_at dot_column)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminantFullRank (leftInverse left_inverse_entries)
open GaussianScalarIdentityDeterminant (identityEntries subst_identityEntries identity_entry_at)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr qone_bounded)
open GaussianCharacteristicFactorBounds (entryBounds)
open GaussianApproximateDeterminantConjugation (reciprocalBound)
open GaussianScalarCramerBound (residual cost)
open GaussianTranslatedNonconstant (recode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def table (A m : PTm n) := inverse A m m
ipra_subst table [subst_inverse]

theorem right_identity (A m : PTm n) (rk : Γ ⊢[PRAAx] rank (transpose A m m) m m ≐ m) :
    Γ ⊢[PRAAx] identityEntries (matrixProduct A (table A m) m) m := by
  ipra_enter [hi,hj] with [rk] using [identityEntries,GaussianScalarIdentityDeterminant.identityRow,
    subst_cell,subst_matrixProduct,subst_table,subst_rank,subst_transpose,GaussianRationalFiberVandermonde.subst_delta]
  ipra_scope [i,j] sh Δ
  let X := table (sh A) (sh m)
  exact (product_lookup (sh A) X (sh m) i j hi hj).eqTrans
    ((right_map_cell (sh A) X (sh m) (sh m) (sh m) i j hi hj).eqSymm.eqTrans
      (inverse_cell (sh A) (sh m) (sh m) i j rk hi hj))

private theorem inverse_agreement (A L R m i j : PTm n)
    (hL : Γ ⊢[PRAAx] identityEntries (matrixProduct L A m) m)
    (hR : Γ ⊢[PRAAx] identityEntries (matrixProduct A R m) m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] recode (cell R i j) ≐ recode (cell L i j) :=
  (identity_left_at (matrixProduct L A m) R m i j hL hi hj).eqSymm.eqTrans
    ((associative_at L A R m i j hi hj).eqTrans (identity_right_at L (matrixProduct A R m) m i j hR hi hj))

private theorem inverse_dot (A L R m i j : PTm n)
    (hL : Γ ⊢[PRAAx] identityEntries (matrixProduct L A m) m)
    (hR : Γ ⊢[PRAAx] identityEntries (matrixProduct A R m) m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] scalarDot R A m i j ≐ scalarDot L A m i j := by
  ipra_qsum_congr [hk] with [hL,hR,hi] using [scalarDot,subst_scalarData,subst_identityEntries,subst_matrixProduct]
  ipra_scope k sh Δ
  let a := sh A
  let l := sh L
  let r := sh R
  let u := sh i
  let v := sh j
  have cells := inverse_agreement a l r (sh m) u k hL hR hi hk
  exact (scalar_body_at r a u v k).eqTrans
    ((qmul_recode_left (cell r u k) (cell a k v)).eqSymm.eqTrans
      ((qmul_congr cells (.eqRefl _)).eqTrans ((qmul_recode_left (cell l u k) (cell a k v)).eqTrans
        (scalar_body_at l a u v k).eqSymm)))

/-- The existing left and right programs agree entrywise after recoding,
so the computed right inverse also satisfies the left inverse equations. -/
theorem left_of_two (A L R m : PTm n)
    (hL : Γ ⊢[PRAAx] identityEntries (matrixProduct L A m) m)
    (hR : Γ ⊢[PRAAx] identityEntries (matrixProduct A R m) m) :
    Γ ⊢[PRAAx] identityEntries (matrixProduct R A m) m := by
  unfold identityEntries GaussianScalarIdentityDeterminant.identityRow
  ipra_enter [hi,hj] with [hL,hR] using [subst_cell,subst_matrixProduct,subst_identityEntries,subst_delta]
  ipra_scope [i,j] sh Δ
  let A' := sh A
  let L' := sh L
  let R' := sh R
  let m' := sh m
  have dots := inverse_dot A' L' R' m' i j hL hR hi
  exact (product_lookup R' A' m' i j hi hj).eqTrans
    (dots.eqTrans ((product_lookup L' A' m' i j hi hj).eqSymm.eqTrans
      (identity_entry_at (matrixProduct L' A' m') m' i j hL hi hj)))

theorem left_identity (A m : PTm n) (hA : Γ ⊢[PRAAx] shape A m m)
    (rk : Γ ⊢[PRAAx] rank A m m ≐ m) (rt : Γ ⊢[PRAAx] rank (transpose A m m) m m ≐ m) :
    Γ ⊢[PRAAx] identityEntries (matrixProduct (table A m) A m) m :=
  left_of_two A (leftInverse A m) (table A m) m (left_inverse_entries A m hA rk) (right_identity A m rt)

private theorem delta_bound (i j : PTm n) : Γ ⊢[PRAAx] bounded (delta i j) one one := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · exact bound_congr (delta_equal i j Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _) qone_bounded
  · exact bound_congr (delta_unequal i j Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianCoefficientNameBounds.bounded_radius_mono_one (zero_le _) MetricTactics.bounded_qzero)

/-- Every entry of a certified right inverse is bounded by the
determinant reciprocal and the original matrix radius. -/
theorem inverse_bound_at (A R m B U i j : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (caps : Γ ⊢[PRAAx] entryBounds A m B) (recip : Γ ⊢[PRAAx] reciprocalBound A m U)
    (id : Γ ⊢[PRAAx] identityEntries (matrixProduct A R m) m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] bounded (cell R i j) (cost m B one U) one := by
  let v := columnVector R m j
  have observed : Γ ⊢[PRAAx] residual A v m one one := by
    ipra_enter [hk] with [id,hj] using [residual,v,subst_columnVector,subst_identityEntries,subst_matrixProduct,one]
    ipra_scope k sh Δ
    have read := (dot_column (sh A) (sh R) (sh m) k (sh j)).eqTrans
      ((product_lookup (sh A) (sh R) (sh m) k (sh j) hk hj).eqSymm.eqTrans
        (identity_entry_at (matrixProduct (sh A) (sh R) (sh m)) (sh m) k (sh j) id hk hj))
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (delta_bound k (sh j))
  have pay : Γ ⊢[PRAAx] le one (B*one) := le_congr (.eqRefl _) (Common.mul_one_right B).eqSymm hB
  have bound := GaussianScalarCramerBound.bound A v m B one one U i hi caps (le_refl _) pay observed recip
  exact bound_congr (column_vector_at R m i j hi) (.eqRefl _) (.eqRefl _) bound

#print axioms left_identity
#print axioms inverse_bound_at

end LeanProofs.IPRA.Analysis.GaussianRationalSquareInverse
