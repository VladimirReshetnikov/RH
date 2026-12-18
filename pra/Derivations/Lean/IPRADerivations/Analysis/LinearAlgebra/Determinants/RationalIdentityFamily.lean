import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalInverseFamily
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius

/-! # A family of full-rank matrices with entries of magnitude at most one -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bound_congr qone_bounded)
open RationalFullRankSolver (fullColumns full_of_left_inverse subst_fullColumns)
open RationalGaussianEmbedding (embed_one embed_zero embed_congr subst_embed)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {J i N : PTm n}

theorem RationalFullRankSolver.identity_full (m : PTm n) :
    Γ ⊢[PRAAx] fullColumns (identityMat m) m m :=
  full_of_left_inverse (matMul_id_left (identityMat m) m m)

theorem RationalEmbeddedLength.identity_entries (m : PTm n) (h : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] entries (identityMat m) m m J := by
  unfold entries column
  ipra_enter [hj,hi] with [h] using [subst_bounded,subst_embed,subst_cell,subst_identityMat]
  ipra_scope [j,i] sh Δ shifting [m,J]
  ipra_cases (eq_or_ne i j) as [same,diff] with [h,hi,hj]
  · have eq := (embed_congr (identityMat_diag m' i j hi hj same)).eqTrans embed_one
    exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianCoefficientNameBounds.bounded_radius_mono_one h qone_bounded)
  have eq := (embed_congr (identityMat_off m' i j hi hj diff)).eqTrans embed_zero
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianMonicResidualRadius.zero_bounded J' one (le_refl one))

namespace RationalDeterminantFamily

open RationalEmbeddedLength (identity_entries subst_entries)
open RationalFullRankSolver (identity_full)

def units (m N : PTm n) := sequence (var 1) N (identityMat m)

ipra_subst units [subst_identityMat]

theorem units_at (m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (units m N) i ≐ identityMat m :=
  sequence_decode (var 1) (x := identityMat m) hi

theorem regular_units (m N : PTm n) : Γ ⊢[PRAAx] regular (units m N) m N := by
  unfold regular
  ipra_enter [hi] using [subst_fullColumns,subst_entry,subst_units]
  ipra_scope i sh Δ shifting [m]
  ipra_rw [units_at m' hi] using [subst_fullColumns]
  exact identity_full _

theorem bounded_units (m N : PTm n) (h : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] boundedEntries (units m N) m N J := by
  unfold boundedEntries
  ipra_enter [hi] with [h] using [subst_entries,subst_entry,subst_units]
  ipra_scope i sh Δ shifting [m]
  ipra_rw [units_at m' hi] using [subst_entries]
  exact identity_entries _ h

#print axioms regular_units
#print axioms bounded_units

end RationalDeterminantFamily
end LeanProofs.IPRA.Analysis
