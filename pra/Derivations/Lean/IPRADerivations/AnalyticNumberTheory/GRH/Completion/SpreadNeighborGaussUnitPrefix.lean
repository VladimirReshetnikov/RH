import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussReferenceDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTriangularBasis

/-! There is an alternative with no discriminant restriction
on the cutoff. In a dual coordinate basis the rows of the
coefficient equations on the initial m vectors restrict to the
corresponding coordinate forms. It suffices to verify the values
through each diagonal position, leaving all later entries free. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact fact_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one coprime_dvd_left)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborAdjugate (factor)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
open Rank.Doubled (selfAdjoint)
open Rank.Cofactor.Stack (stack subst_stack cellAt read_cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero)

open GaussianRationalFiberVandermonde (delta subst_delta)
open SpreadNeighborTriangularBasis (upper leading)
open SpreadNeighborBlockDeterminant (lastUnit subst_lastUnit)
open GaussianRationalSyntheticDivision (qone)

def pivotRow (T : PTm 2) (m z i : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
    cell (trace T (quo (Syn.shift i) (Syn.shift m)) (Syn.shift z)) (rem (Syn.shift i) (Syn.shift m)) (var 0) ≐
      GaussianRationalFiberVandermonde.delta (Syn.shift i) (var 0))

def pivots (T : PTm 2) (m f z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f*Syn.shift m) ⟶
    pivotRow T (Syn.shift m) (Syn.shift z) (var 0))

ipra_subst pivotRow [Syn.subst_shift,Syn.shift_subst,subst_trace,subst_cell,subst_delta]
ipra_subst pivots [Syn.subst_shift,Syn.shift_subst,subst_pivotRow]

theorem pivot_unit (T : PTm 2) (d m f z i : PTm n)
    (room : Γ ⊢[PRAAx] le (f*m) d) (hi : Γ ⊢[PRAAx] lt i (f*m))
    (row : Γ ⊢[PRAAx] pivotRow T m z i) :
    Γ ⊢[PRAAx] lastUnit (front T d m f z) i := by
  unfold lastUnit
  ipra_enter [hj] with [room,hi] using [subst_front,subst_cell,subst_delta]
  have a := le_trans hi room
  have b := le_trans hj a
  refine (transpose_lookup _ _ _ _ _ a b).eqTrans ((read_cell _ _ _ _ _ _ _ _ b a).eqTrans ?_)
  unfold cellAt
  refine (sel_zero (eqb_of_ne (.impI ?_))).eqTrans (row.allOpen.wk.impE hj)
  exact le_lt_absurd _ Prf.hyp0 hi.wk

theorem pivot_det (T : PTm 2) (d m f z : PTm n)
    (room : Γ ⊢[PRAAx] le (f*m) d) (h : Γ ⊢[PRAAx] pivots T m f z) :
    Γ ⊢[PRAAx] scalarDet (stack T axes d m f z) d ≐ qone := by
  have u : Γ ⊢[PRAAx] upper (front T d m f z) (f*m) := by
    unfold upper
    ipra_enter [hi] with [room] using [subst_front,subst_lastUnit]
    exact pivot_unit T _ _ _ _ _ room hi (h.allOpen.wk.impE hi)
  exact (leading_det T _ _ _ _ room).eqTrans (leading u (le_refl _))

#print axioms pivot_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
