import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDiscriminantScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPartMatrix

/-! Matrix programs for the source certificate. The signed scalar
is real, so multiplication by it commutes with the adjoint even
when the original matrix entries are not reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDiscriminantMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta delta_canonical)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalConjugation (point_mul point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborTraceScale (scaled subst_scaled entry)
open SpreadNeighborIntegral (integer subst_integer integral subst_integral)
open SpreadNeighborIntegralProduct (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X Z N s i j : PTm n}

def body : PTm 2 :=
  let z := sndT (var 1)
  qmul (fstT z) (cell (sndT z) (fstT (var 1)) (var 0))

def scale (s X N : PTm n) := table body N (pairT s X)

def diagonalBody : PTm 2 :=
  qmul (sndT (var 1)) (delta (fstT (var 1)) (var 0))

def diagonal (s N : PTm n) := table diagonalBody N s

ipra_subst scale [subst_table]
ipra_subst diagonal [subst_table]

theorem scale_at (s X : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (scale s X N) i j ≐ qmul s (cell X i j) := by
  refine (at_cell body _ hi hj).eqTrans ?_
  ipra_eval [body,subst_qmul,subst_cell]

theorem diagonal_at (s : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (diagonal s N) i j ≐ qmul s (delta i j) := by
  refine (at_cell diagonalBody _ hi hj).eqTrans ?_
  ipra_eval [diagonalBody,subst_qmul,subst_delta]

theorem scales (s X N : PTm n) : Γ ⊢[PRAAx] scaled (scale s X N) X s N := by
  ipra_enter [hi,hj] using [subst_scale,subst_qmul,subst_cell]
  exact scale_at _ _ hi hj

theorem adjoint_scales (a b X N : PTm n) :
    Γ ⊢[PRAAx] scaled (adjoint (scale (signed a b) X N) N N) (adjoint X N N) (signed a b) N := by
  ipra_enter [hi,hj] using [subst_scale,subst_qmul,subst_adjoint,subst_cell,subst_signed]
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (scale_at _ _ hj hi)).eqTrans ((point_mul _ _).eqTrans ?_))
  exact qmul_congr (point_embed _) (adjoint_at _ _ _ _ _ hj hi).eqSymm

theorem integral_scaled (h : Γ ⊢[PRAAx] scaled Z X s N) (hs : Γ ⊢[PRAAx] integer s)
    (hx : Γ ⊢[PRAAx] integral X N) : Γ ⊢[PRAAx] integral Z N := by
  ipra_enter [hi,hj] with [h,hs,hx] using [subst_scaled,subst_integer,subst_integral,subst_cell]
  ipra_rw [entry h hi hj] using [subst_integer]
  exact multiply hs (SpreadNeighborResidueMatrix.entry hx hi hj)

theorem integral_diagonal (N : PTm n) (hs : Γ ⊢[PRAAx] integer s) :
    Γ ⊢[PRAAx] integral (diagonal s N) N := by
  ipra_enter [hi,hj] with [hs] using [subst_diagonal,subst_integer,subst_cell]
  ipra_rw [diagonal_at _ hi hj] using [subst_integer]
  exact multiply hs (SpreadNeighborIdentity.integral_entry (recode_eq _ (delta_canonical _ _)))

#print axioms adjoint_scales
#print axioms integral_diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDiscriminantMatrix
