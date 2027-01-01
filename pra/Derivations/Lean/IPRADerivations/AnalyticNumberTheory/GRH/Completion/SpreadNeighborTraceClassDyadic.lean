import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOnesColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTensor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRepeatedFrame

/-! For a conductor which is a power of two, the cyclotomic
factor has the shape pI with p the degree. This construction
realizes pI for every p, independently of that identification. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open SpreadNeighborRepeatedColumns (offset_lt)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)
variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open SpreadNeighborRepeatedTrace (tiles subst_tiles)
open SpreadNeighborRepeatedColumns (copies subst_copies)
open SpreadNeighborIntegral (integral subst_integral subst_integer)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero)
open SpreadNeighborCoefficientCount (natural_signed)
open SourceCoefficientReductionSignedScalar (signed_canonical)
open SpreadNeighborNumerator (integer_of_signed)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalHorner (qzero)

def dyadic (p : PTm n) := tiles (scalar p) one p
def dyadicFrame (p : PTm n) := copies (ones p) p one p

ipra_subst dyadic [subst_scalar,subst_tiles]
ipra_subst dyadicFrame [subst_ones,subst_copies]

theorem unit_quotient (i : PTm n) : Γ ⊢[PRAAx] quo i one ≐ i :=
  (div_mod_unique_at (q := i) (r := zero) (Common.pos_of_one_le (le_refl one))
    (((one_mul i).eqSymm).eqTrans (add_zero _).eqSymm) (le_refl one)).andE₁

theorem diagonal (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] cell (dyadic p) i j ≐ sel (eqb i j) (naturalPoint p) qzero := by
  refine (SpreadNeighborRepeatedTrace.read _ _ hi hj).eqTrans ?_
  unfold SpreadNeighborRepeatedTrace.tile
  have h : Γ ⊢[PRAAx] le one one := le_refl one
  ipra_rw [scalar_at (inner i h) (inner j h) p,unit_quotient i,unit_quotient j] using [sel]

theorem dyadic_integral (p : PTm n) : Γ ⊢[PRAAx] integral (dyadic p) p := by
  ipra_enter [hi,hj] using [subst_integer,subst_cell,subst_dyadic]
  ipra_rw [diagonal hi hj] using [subst_integer]
  ipra_rcases eq_or_ne (var 1 : PTm (n+2)) (var 0) as e | e
  · ipra_rw [sel_one (eqb_of_eq e),natural_signed] using [subst_integer]
    exact integer_of_signed (recode_eq _ (signed_canonical _ _))
  · ipra_rw [sel_zero (eqb_of_ne e),← natural_point_zero,natural_signed] using [subst_integer]
    exact integer_of_signed (recode_eq _ (signed_canonical _ _))

theorem dyadic_gram (p : PTm n) :
    Γ ⊢[PRAAx] same (dyadic p) (gram (dyadicFrame p) (p*p) p) p p := by
  have h := SpreadNeighborRepeatedColumns.primal (Γ := Γ) p (le_refl one) (ones_frame p)
  ipra_rw [one_mul] at h using [subst_same,subst_gram,subst_tiles]
  exact h

#print axioms diagonal
#print axioms dyadic_integral
#print axioms dyadic_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker
