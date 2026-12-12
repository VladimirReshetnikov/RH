import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussAdjugate

/-! Construct an integral matrix whose first m columns are the
actual rows of the combined trace form. Transposition matches
the left adjugate identity. Later columns are arbitrary, so
nonsingularity of the full trace combination is unnecessary. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborAdjugate (adjugate subst_adjugate)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborPartMatrix (subst_table at_cell)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

def weight (A : System) (x j k : PTm n) :=
  entry A.T (inst1 A.q x) (inst1 A.f x) (inst1 A.r x) (inst1 A.z x) j k

def fill (A : System) (C : PTm 3) (m x j k : PTm n) :=
  sel (eqb (monus m j) zero) (inst3 C k j x) (weight A x j k)

def cells (A : System) (C : PTm 3) : PTm 2 :=
  let z := sndT (var 1)
  signed (fill A C (fstT z) (sndT z) (var 0) (fstT (var 1))) zero

def matrix (A : System) (C : PTm 3) (m x : PTm n) :=
  SpreadNeighborPartMatrix.table (cells A C) (inst1 A.d x) (pairT m x)

def good (A : System) (C : PTm 3) (m x : PTm n) :=
  coprime (disc (matrix A C m x) (inst1 A.d x) (inst1 A.q x)) (inst1 A.q x)

ipra_subst weight [subst_entry]
ipra_subst fill [sel,subst_weight]
ipra_subst matrix [subst_table]
ipra_subst good [subst_coprime,subst_matrix,subst_disc]

theorem matrix_at (A : System) (C : PTm 3) (m x j k : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (inst1 A.d x)) (hj : Γ ⊢[PRAAx] lt j (inst1 A.d x)) :
    Γ ⊢[PRAAx] cell (matrix A C m x) k j ≐ signed (fill A C m x j k) zero := by
  refine (at_cell (cells A C) (pairT m x) hk hj).eqTrans ?_
  ipra_eval [cells,subst_signed,subst_fill]

theorem integer_matrix (A : System) (C : PTm 3) (m x : PTm n) :
    Γ ⊢[PRAAx] integral (matrix A C m x) (inst1 A.d x) := by
  ipra_enter [hk,hj] using [subst_integer,subst_cell,subst_matrix,subst_inst1]
  exact SpreadNeighborCoprimeClearing.replace (matrix_at A C _ _ _ _ hk hj).eqSymm
    (SpreadNeighborDiscriminantScalar.integer_signed _ _)

theorem first (A : System) (C : PTm 3) (m x j k : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 A.q x)) (dim : Γ ⊢[PRAAx] le m (inst1 A.d x))
    (hk : Γ ⊢[PRAAx] lt k (inst1 A.d x)) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] holds (cell (matrix A C m x) k j) (inst1 A.q x) (weight A x j k) := by
  have e : Γ ⊢[PRAAx] fill A C m x j k ≐ weight A x j k :=
    sel_zero (eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 hj.wk)))
  ipra_rw [matrix_at A C _ _ _ _ hk (le_trans hj dim),e] using [subst_holds,subst_signed]
  exact natural _ _ hq

#print axioms integer_matrix

end Cofactor

#print axioms Cofactor.first

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
