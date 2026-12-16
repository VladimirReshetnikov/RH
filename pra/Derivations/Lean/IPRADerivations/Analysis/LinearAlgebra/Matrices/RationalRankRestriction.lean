import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAbsorbedRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns

/-! # Restriction of a rational matrix to a column space

Use the empty initial basis so that the gain is exactly the
selected rank. A right factor can only decrease this rank.
The nullity of a restriction therefore loses at most the
codimension of its domain. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalMatrixAlgebra
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalOrthogonalBasis (absorbGain absorbGain_le_cols absorbCols_kernel_complement
  positivePivots_zero subst_absorbRank)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G X Y C m k s : PTm n}

def nullity (G X m k : PTm n) := monus k (selectedRank G X m k)

ipra_subst nullity [selectedRank]

theorem rank_gain (X k : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] selectedRank G X m k ≐ absorbGain G zero X m zero k :=
  (absorbCols_kernel_complement G zero X m zero k sym piv
    (positivePivots_zero _)).andE₂.andE₂.andE₁.eqTrans (zero_add _)

theorem rank_nullity (X k : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] k ≐ selectedRank G X m k + nullity G X m k :=
  eq_add_of_le (le_congr (rank_gain X k sym piv).eqSymm (.eqRefl _)
    (absorbGain_le_cols G zero X m zero k))

theorem rank_of_factor (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m)
    (factor : Γ ⊢[PRAAx] matEq (matMul Y C m k s) X m s) :
    Γ ⊢[PRAAx] le (selectedRank G X m s) (selectedRank G Y m k) :=
  le_congr (rank_gain X s sym piv).eqSymm (rank_gain Y k sym piv).eqSymm
    (gain_le G zero X Y C m zero s k sym piv (positivePivots_zero _) factor)

theorem nullity_restriction (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m)
    (factor : Γ ⊢[PRAAx] matEq (matMul Y C m k s) X m s) :
    Γ ⊢[PRAAx] le (s + nullity G Y m k) (nullity G X m s + k) := by
  have h := rank_of_factor sym piv factor
  have x := rank_nullity X s sym piv
  have y := rank_nullity Y k sym piv
  ipra_le! with [h,x,y]

/-- Restrict to s columns, with dimensions expressed in blocks
of width w. The original space of interest has dimension d and
the restriction has codimension e in it. No divisibility property
of intermediate ranks is required. -/
theorem scaled_restriction {w d e i c : PTm n} (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m) (hw : Γ ⊢[PRAAx] le one w)
    (factor : Γ ⊢[PRAAx] matEq (matMul Y C m k s) X m s)
    (width : Γ ⊢[PRAAx] s+w*e ≐ w*d)
    (rank : Γ ⊢[PRAAx] selectedRank G Y m k ≐ w*i)
    (ker : Γ ⊢[PRAAx] nullity G X m s ≐ w*c) :
    Γ ⊢[PRAAx] le d (c+i+e) := by
  have a := rank_of_factor sym piv factor
  have h := le_congr (rank_nullity X s sym piv).eqSymm (congrAdd rank ker)
    (add_le_add_right _ a)
  apply Common.mul_cancel_le hw
  exact le_congr width (by ipra_ring) (add_le_add_right (w*e) h)

theorem rank_from_nullity {w r d : PTm n} (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m) (hw : Γ ⊢[PRAAx] le one w)
    (ker : Γ ⊢[PRAAx] nullity G Y m (w*d) ≐ w*r) :
    Γ ⊢[PRAAx] selectedRank G Y m (w*d) ≐ w*monus d r := by
  have h := (rank_nullity Y (w*d) sym piv).eqTrans (congrAdd (.eqRefl _) ker)
  have le := Common.mul_cancel_le hw (le_congr (.eqRefl _) h.eqSymm (le_add_left _ _))
  have e := congrMul (.eqRefl w) (eq_add_of_le le)
  exact le_antisymm (by ipra_le! with [h,e]) (by ipra_le! with [h,e])

#print axioms scaled_restriction
#print axioms rank_from_nullity
#print axioms rank_nullity
#print axioms rank_of_factor
#print axioms nullity_restriction

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
