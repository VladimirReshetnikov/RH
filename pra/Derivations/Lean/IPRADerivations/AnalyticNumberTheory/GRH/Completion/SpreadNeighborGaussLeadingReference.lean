import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussLeadingBlock

/-! Use the first f·m coordinates of the original trace
systems. In the reference ordering these coordinates form m
copies of a trace basis. Each trace-component equation supplies
one block of m rows. A determinant certificate for this smaller
reference matrix then applies at all ambient dimensions. -/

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

def traceRow (T : PTm 2) (S m f z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f*Syn.shift m) ⟶
    cell (trace T (quo (Syn.shift i) (Syn.shift m)) (Syn.shift z)) (rem (Syn.shift i) (Syn.shift m)) (var 0) ≐
      cell (Syn.shift S) (Syn.shift i) (var 0))

def rows (T : PTm 2) (S m f z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f*Syn.shift m) ⟶
    traceRow T (Syn.shift S) (Syn.shift m) (Syn.shift f) (Syn.shift z) (var 0))

ipra_subst traceRow [Syn.subst_shift,Syn.shift_subst,subst_trace,subst_cell]
ipra_subst rows [Syn.subst_shift,Syn.shift_subst,subst_traceRow]

theorem rows_at {T : PTm 2} {S m f z i j : PTm n} (parts : Γ ⊢[PRAAx] rows T S m f z)
    (hi : Γ ⊢[PRAAx] lt i (f*m)) (hj : Γ ⊢[PRAAx] lt j (f*m)) :
    Γ ⊢[PRAAx] cell (trace T (quo i m) z) (rem i m) j ≐ cell S i j := by
  have h : Γ ⊢[PRAAx] traceRow T S m f z i := by ipra_elim parts at i with [hi] using [subst_traceRow]
  ipra_elim h at j with [hj] using [subst_trace,subst_cell]

theorem leading_reference (T : PTm 2) (d m f z S : PTm n)
    (room : Γ ⊢[PRAAx] le (f*m) d) (parts : Γ ⊢[PRAAx] rows T S m f z) :
    Γ ⊢[PRAAx] scalarDet (stack T axes d m f z) d ≐ scalarDet S (f*m) := by
  refine (leading_det T _ _ _ _ room).eqTrans (SpreadNeighborDeterminantPull.congr ?_)
  ipra_enter [hi,hj] with [room,parts] using [subst_front,subst_cell,subst_rows]
  have h := rows_at parts hi hj
  have a := le_trans hi room
  have b := le_trans hj room
  refine (transpose_lookup _ _ _ _ _ a b).eqTrans
    ((read_cell _ _ _ _ _ _ _ _ b a).eqTrans ?_)
  unfold cellAt
  refine (sel_zero (eqb_of_ne (.impI ?_))).eqTrans h
  exact le_lt_absurd _ Prf.hyp0 hi.wk

theorem reference_units (B : Data) (S y u J : PTm n)
    (dim : Γ ⊢[PRAAx] le (probeWidth B y) (inst1 B.D y))
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (src : Γ ⊢[PRAAx] SpreadNeighborBox.system B.T B.V (inst1 B.F y) (inst1 B.D y) y)
    (parts : Γ ⊢[PRAAx] rows B.T S (probeWidth B y) (inst1 B.F y) y)
    (mul : Γ ⊢[PRAAx] qmul (factor u) (scalarDet S (inst1 B.F y*probeWidth B y)) ≐ signed J zero)
    (hp : Γ ⊢[PRAAx] le one J) (unit : Γ ⊢[PRAAx] coprime J (fact (succ (inst1 B.K y)))) :
    Γ ⊢[PRAAx] determinants B axes y := by
  have e := leading_reference B.T _ _ _ _ _ room parts
  exact all_units B axes y (factor u) J (integral_columns B axes y dim src)
    (SpreadNeighborDiscriminantScalar.integer_signed _ _)
    ((qmul_congr e (.eqRefl _)).eqTrans ((qmul_commutative _ _).eqTrans mul)) hp unit

#print axioms reference_units

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
