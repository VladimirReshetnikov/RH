import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicFactorBounds
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance
import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.RationalRowSpanGaussianEmbedding

/-! # Entrywise errors of rectangular rational matrices

The comparison uses the original rational entries. Passing to a
Gaussian matrix preserves the bound with the same denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalMatrixMagnitude

open_ipra
open GaussianCharacteristicFactorBounds (entryDistances rowDistances)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open GaussianRationalMetric (subst_distanceBounded)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalDivision (subtract subst_subtract)
open RationalGaussianEmbedding (distance_abs_iff)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C R N V P Q : PTm n}

def rowError (A C i N V : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ rationalLE (scalarAbs (subtract
    (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift C) (Syn.shift i) (var 0)))) (Syn.shift V))

def error (A C R N V : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    rowError (Syn.shift A) (Syn.shift C) (var 0) (Syn.shift N) (Syn.shift V))

ipra_subst rowError [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_scalarAbs,subst_subtract,subst_cell]
ipra_subst error [Syn.shift_subst,Syn.subst_shift,subst_rowError]

theorem error_at {i j : PTm n} (h : Γ ⊢[PRAAx] error A C R N V)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract (cell A i j) (cell C i j))) V := by
  have row : Γ ⊢[PRAAx] rowError A C i N V := by
    ipra_elim h at i with [hi] using [error,subst_rowError]
  ipra_elim row at j with [hj] using [rowError,subst_rationalLE,subst_scalarAbs,subst_subtract,subst_cell]

theorem matrix_distances (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] error A C N N (fraction P Q)) :
    Γ ⊢[PRAAx] entryDistances (matrix A N N) (matrix C N N) N P Q := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [hQ,h] using [subst_error,subst_fraction,subst_matrix,
    subst_distanceBounded,subst_cell]
  exact distance_congr (matrix_lookup _ _ _ _ _ hi hj).eqSymm (matrix_lookup _ _ _ _ _ hi hj).eqSymm
    (.eqRefl _) (.eqRefl _) ((distance_abs_iff _ _ _ hQ).iffMpr (error_at h hi hj))

#print axioms error_at
#print axioms matrix_distances

end LeanProofs.IPRA.Analysis.RationalMatrixMagnitude
