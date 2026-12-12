import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussUnitPrefix

/-! For an initial unitriangular trace block there are no
primes to exclude in the determinant test. The resulting
density theorem keeps every primitive frequency of every
conductor in the prescribed range. -/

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

open GaussianRationalSyntheticDivision (qone)
open SourceCoefficientReductionSignedScalar (signed_one)

theorem unit_matrix {M d q : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (det : Γ ⊢[PRAAx] scalarDet M d ≐ qone) :
    Γ ⊢[PRAAx] coprime (Rank.Cofactor.disc M d q) q := by
  unfold Rank.Cofactor.disc
  ipra_rw [det.eqTrans signed_one.eqSymm] using [subst_coprime,subst_residue]
  have g := (Rank.Cofactor.natural q one (le_trans Common.one_le_two hq)).andE₂
  exact PowerResidue.cop_of_sol hq (PowerResidue.gcd_one_left q)
    ((congrAp2 remF (Common.mul_one_right _) (.eqRefl _)).eqTrans g)

theorem pivot_units (B : Data) (y : PTm n)
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] pivots B.T (probeWidth B y) (inst1 B.F y) y) :
    Γ ⊢[PRAAx] determinants B axes y := by
  have e : Γ ⊢[PRAAx] scalarDet (commonMatrix B axes y) (inst1 B.D y) ≐ qone :=
    pivot_det B.T _ _ _ _ room h
  unfold determinants
  ipra_enter [_hi,hq] with [e] using [subst_inst1,subst_invertible,subst_scalarDet,
    subst_commonMatrix,GaussianRationalSyntheticDivision.subst_qone]
  exact unit_matrix (le_of_lt hq) e

theorem density_of_pivots (B : Data) (A : Program)
    (Q : PTm 2) (p i x D a R w y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] le one (inst1 B.F y))
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (src : Γ ⊢[PRAAx] SpreadNeighborBox.system B.T B.V (inst1 B.F y) (inst1 B.D y) y)
    (s : Γ ⊢[PRAAx] selfAdjoint B.T (inst1 B.D y) (inst1 B.F y) y)
    (h : Γ ⊢[PRAAx] hitAt B two R w y)
    (u : Γ ⊢[PRAAx] pivots B.T (probeWidth B y) (inst1 B.F y) y)
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let W := denominator B y
      let T := total (model (primitiveData B)).debit f (inst1 B.K y) y
      le (two*(J*W)) (two*(weighted A Q i x*W)+two*(J*T)+J*W)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a := by
  exact density_of_primitive B axes A Q _ _ _ _ _ _ _ _ hd hf room src s h
    (pivot_units B y room u) comparison

#print axioms density_of_pivots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
