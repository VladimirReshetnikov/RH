import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithReturn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBases
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeDet

/-! Take any pair of compatible integral bases for the residual
form and the unimodular binary packet. Interleaving keeps
an integral inverse and preserves the determinant norm. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero canonical
  canonical_congr qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point point_add point_sub point_mul point_congr point_zero point_one)
open SpreadCodedCyclotomicGramInverse (point_delta delta_symm_eq isIntCell_delta primeBlock
  primeInv primeInv_at primeBlock_cell_eq_sub subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

open GaussianRationalFiberVandermonde (table_scalar_shape)
open GaussianScalarDeterminant (scalarDet)

def program (x w u k : PTm n) (f : Bases n) := chart (frame x w) f.L f.R u k
def inverse (x w u k : PTm n) (f : Bases n) :=
  unchart (SpreadNeighborSplitChart.back x w) f.H f.K u k

theorem assemble {f : Bases n} (x w : PTm n) (hk : Γ ⊢[PRAAx] le k u)
    (h : Γ ⊢[PRAAx] valid B u f) :
    let U := program x w u k f
    let F := inverse x w u k f
    let N := two*u
    Γ ⊢[PRAAx] integerCells U N ⋏ integerCells F N ⋏
      same (rightMap U F N N N) (matId N) N N ⋏
      same (rightMap F U N N N) (matId N) N N := by
  intro U F N
  unfold valid compatible at h
  ipra_rcases h as ⟨a,b,c,d,l,r,_⟩
  have i : Γ ⊢[PRAAx] same (rightMap F U N N N) (matId N) N N :=
    chart_inverse hk (back_frame x w) l r
  exact .andI (chart_integer hk (four_integer _ _ _ _) a b)
    (.andI (unchart_integer hk (SpreadNeighborSplitChart.back_integer x w) c d)
      (.andI (reverse_pair (table_scalar_shape _ _ _ _) i) i))

theorem unit_of_bases {f : Bases n} (x w : PTm n) (hk : Γ ⊢[PRAAx] le k u)
    (h : Γ ⊢[PRAAx] valid B u f) :
    let D := scalarDet (program x w u k f) (two*u)
    Γ ⊢[PRAAx] qmul (point D) D ≐ qone := by
  have v := assemble x w hk h
  exact integral_unit v.andE₁ v.andE₂.andE₁ v.andE₂.andE₂.andE₁

#print axioms assemble
#print axioms unit_of_bases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
