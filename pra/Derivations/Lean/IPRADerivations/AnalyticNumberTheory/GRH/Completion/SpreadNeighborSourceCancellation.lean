import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianBezout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegralProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRowTests

/-! Cancel the source trace form on integral columns.
V S + D E = I is a finite witness that S is invertible modulo D.
The inverse reader G need only be integral after clearing D.
Neither S nor its exact rational inverse must be unimodular. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSourceCancellation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (recode recode_eq recode_canonical recode_congr)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadMatrixTrace (same subst_same assoc read)
open SpreadNeighborIntegral (integer subst_integer integral subst_integral)
open SpreadNeighborIntegralProduct (matrix add)
open SpreadNeighborNumerator (integer_of_signed)
open SpreadNeighborResidueMatrix (entry)
open SpreadNeighborTraceScale (scaled subst_scaled times)
open SpreadNeighborBezout (unit subst_unit reconstruct)
open SpreadNeighborClearing (clear subst_clear)
open SpreadNeighborPartMatrix (table subst_table at_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverse (S V E D N : PTm n) :=
  integral V N ⋏ integral E N ⋏ unit (rightMap V S N N N) E D N

def body : PTm 2 :=
  let z := sndT (var 1)
  clear (cell (fstT z) (fstT (var 1)) (var 0)) (sndT z)

def numerator (G D N : PTm n) := table body N (pairT G D)

ipra_subst inverse [subst_integral,subst_unit,subst_rightMap]
ipra_subst numerator [subst_table]

variable {S V E D N X Z Y G i j : PTm n}

theorem cell_at (G D : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (numerator G D N) i j ≐ clear (cell G i j) D := by
  refine (at_cell body _ hi hj).eqTrans ?_
  ipra_eval [body,subst_clear,subst_cell]

theorem cleared (h : Γ ⊢[PRAAx] SpreadNeighborRowTests.scaled G N D) :
    Γ ⊢[PRAAx] integral (numerator G D N) N ⋏ scaled (numerator G D N) G (signed D zero) N := by
  refine .andI ?_ ?_
  · ipra_enter [hi,hj] with [h] using [SpreadNeighborRowTests.subst_scaled,
      subst_integer,subst_cell,subst_numerator]
    ipra_rw [cell_at _ _ hi hj] using [subst_integer]
    exact SpreadNeighborRowTests.entry h hi hj
  · ipra_enter [hi,hj] using [subst_numerator,subst_signed,subst_cell,GaussianRationalHorner.subst_qmul]
    exact (cell_at _ _ hi hj).eqTrans (qmul_commutative _ _)

theorem transfer (e : Γ ⊢[PRAAx] same X Y N N) (h : Γ ⊢[PRAAx] integral Y N) :
    Γ ⊢[PRAAx] integral X N := by
  ipra_enter [hi,hj] with [e,h] using [subst_same,subst_integral,subst_integer,subst_cell]
  ipra_rw [read e hi hj] using [subst_integer]
  exact entry h hi hj

theorem recover {q r : PTm n} (e : Γ ⊢[PRAAx] r ≐ recode q) (h : Γ ⊢[PRAAx] integer r) :
    Γ ⊢[PRAAx] integer q :=
  integer_of_signed (((recode_eq _ (recode_canonical q)).eqSymm.eqTrans
    (recode_congr e.eqSymm)).eqTrans h)

theorem cancel (a : Γ ⊢[PRAAx] inverse S V E D N)
    (v : Γ ⊢[PRAAx] scaled Z X (signed D zero) N)
    (h : Γ ⊢[PRAAx] integral (rightMap S X N N N) N) (g : Γ ⊢[PRAAx] integral Z N) :
    Γ ⊢[PRAAx] integral X N := by
  ipra_obtain ⟨hv,he,u⟩ := a
  have l := transfer (assoc V S X N N N N) (matrix hv h)
  have r := matrix he g
  ipra_enter [hi,hj] with [u,v,l,r] using [subst_unit,subst_scaled,subst_signed,subst_integral,
    subst_rightMap,subst_integer,subst_cell]
  exact recover (reconstruct u v hi hj) (add (entry l hi hj) (entry r hi hj))

theorem act (a : Γ ⊢[PRAAx] inverse S V E D N)
    (w : Γ ⊢[PRAAx] SpreadNeighborRowTests.scaled G N D)
    (h : Γ ⊢[PRAAx] integral (rightMap (rightMap S G N N N) Y N N N) N)
    (g : Γ ⊢[PRAAx] integral Y N) :
    Γ ⊢[PRAAx] integral (rightMap G Y N N N) N := by
  have v := cleared w
  exact cancel a (times Y v.andE₂) (transfer (SpreadMatrixTrace.flip (assoc _ _ _ _ _ _ _)) h)
    (matrix v.andE₁ g)

#print axioms act

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSourceCancellation
