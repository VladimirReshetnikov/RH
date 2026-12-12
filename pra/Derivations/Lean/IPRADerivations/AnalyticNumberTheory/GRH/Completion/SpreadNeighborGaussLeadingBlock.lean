import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussDeterminantTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPaddedDeterminant

/-! Complete the simultaneous trace columns by actual coordinate
vectors. In the transpose each row after the first f·m is a unit
row. Removing these rows in descending order leaves exactly the
leading f·m square, with no restriction on the lower left block. -/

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
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open SpreadNeighborBlockDeterminant (lastUnit subst_lastUnit last at_size)
open Rank.Cofactor.Stack (stack subst_stack cellAt read_cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open SourceCoefficientReductionSignedScalar (signed_zero signed_one)

def axes : PTm 3 := eqb (var 1) (var 0)

theorem axis (i j z : PTm n) :
    Γ ⊢[PRAAx] signed (inst3 axes i j z) zero ≐ GaussianRationalFiberVandermonde.delta j i := by
  change Γ ⊢[PRAAx] signed (Syn.subst ![i,j,z] axes) zero ≐ _
  simp only [axes,subst_eqb,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  ipra_rcases eq_or_ne j i as h | h
  · ipra_rw [eqb_of_eq h,signed_one,delta_equal _ _ h] using [subst_signed]
  · ipra_rw [eqb_of_ne h,signed_zero,delta_unequal _ _ h] using [subst_signed]

theorem trailing_axis (T : PTm 2) (d m f z j : PTm n)
    (outside : Γ ⊢[PRAAx] le (f*m) j) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] lastUnit (transpose (stack T axes d m f z) d d) j := by
  unfold lastUnit
  ipra_enter [hi] with [outside,hj] using [subst_transpose,subst_stack,subst_cell,subst_delta]
  have a := le_trans hi hj
  refine (transpose_lookup _ _ _ _ _ hj a).eqTrans
    ((read_cell _ _ _ _ _ _ _ _ a hj).eqTrans ?_)
  unfold cellAt
  exact (sel_one (eqb_of_eq outside)).eqTrans (axis _ _ _)

def front (T : PTm 2) (d m f z : PTm n) := transpose (stack T axes d m f z) d d
ipra_subst front [subst_transpose,subst_stack]

theorem remove_axes (T : PTm 2) (d m f z k : PTm n) (h : Γ ⊢[PRAAx] le (f*m+k) d) :
    Γ ⊢[PRAAx] scalarDet (front T d m f z) (f*m+k) ≐ scalarDet (front T d m f z) (f*m) := by
  ipra_binduct_upto k using [subst_front,subst_scalarDet]
  · ipra_rw [add_zero] using [subst_scalarDet]
  · ipra_step [ih,hj] with [h] using [subst_front,subst_scalarDet]
    ipra_rw [add_succ] using [subst_scalarDet]
    exact (last (trailing_axis T _ _ _ _ _ (le_add_right _ _) (by ipra_le sl h + sl hj))).eqTrans ih

theorem leading_det (T : PTm 2) (d m f z : PTm n) (room : Γ ⊢[PRAAx] le (f*m) d) :
    Γ ⊢[PRAAx] scalarDet (stack T axes d m f z) d ≐ scalarDet (front T d m f z) (f*m) := by
  have e := eq_add_of_le room
  exact (scalar_det_transpose _ _).eqSymm.eqTrans ((at_size _ e).eqTrans
    (remove_axes T _ _ _ _ _ (le_congr e (.eqRefl _) (le_refl d))))

#print axioms leading_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
