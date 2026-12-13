import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithFactors

/-! Choose an arbitrary integral basis for each packet and
interleave the selected columns. The inverse order is applied
to rows. -/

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

open SpreadNeighborOrdinaryBlock (lt_two_cases)
open RationalArithmetic (select select_zero select_one)
variable {a b x y r : PTm n} {L R H K T : PTm n}

def chart (X L R u k : PTm n) :=
  front (kron X L two two u u) (kron X R two two u u) u k
def unchart (Y H K u k : PTm n) :=
  rear (kron Y H two two u u) (kron Y K two two u u) u k

ipra_subst chart [subst_front,subst_kron]
ipra_subst unchart [subst_rear,subst_kron]

theorem chart_integer (hk : Γ ⊢[PRAAx] le k u) (hx : Γ ⊢[PRAAx] integerCells X two)
    (hl : Γ ⊢[PRAAx] integerCells L u) (hr : Γ ⊢[PRAAx] integerCells R u) :
    Γ ⊢[PRAAx] integerCells (chart X L R u k) (two*u) :=
  front_integer hk (integerCells_of_isKron (kron_isKron _ _ _ _ _ _) hx hl)
    (integerCells_of_isKron (kron_isKron _ _ _ _ _ _) hx hr)

theorem rear_integer (hk : Γ ⊢[PRAAx] le k u)
    (ha : Γ ⊢[PRAAx] integerCells A (two*u)) (hb : Γ ⊢[PRAAx] integerCells B (two*u)) :
    Γ ⊢[PRAAx] integerCells (rear A B u k) (two*u) := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [hk,ha,hb] using [subst_rear,subst_cell,subst_isIntCell,subst_integerCells]
  ipra_scope [v,w] sh Δ shifting [A,B,k,u]
  have a := rear_row A' B' k' hi
  unfold matchesRow at a
  ipra_specialize a at w as e with [hj] using [subst_cell]
  refine isIntCell_congr e.eqSymm (integerCells_at ?_ (index_lt hk hi) hj)
  unfold packet
  ipra_cases (lt_two_cases (unpack hk hi).andE₁) as [l,r] with [ha,hb]
  · ipra_rw [select_zero _ _ _ l] using [subst_integerCells]
    exact ha
  · ipra_rw [select_one _ _ _ r] using [subst_integerCells]
    exact hb

theorem unchart_integer (hk : Γ ⊢[PRAAx] le k u) (hy : Γ ⊢[PRAAx] integerCells Y two)
    (hh : Γ ⊢[PRAAx] integerCells H u) (hg : Γ ⊢[PRAAx] integerCells K u) :
    Γ ⊢[PRAAx] integerCells (unchart Y H K u k) (two*u) :=
  rear_integer hk (integerCells_of_isKron (kron_isKron _ _ _ _ _ _) hy hh)
    (integerCells_of_isKron (kron_isKron _ _ _ _ _ _) hy hg)

theorem packet_kron (X L R : PTm n) (hi : Γ ⊢[PRAAx] lt i (two*u)) (hk : Γ ⊢[PRAAx] le k u) :
    Γ ⊢[PRAAx] isKron (packet (kron X L two two u u) (kron X R two two u u) u k i)
      X (select (side u k i) L R) two two u u := by
  unfold packet
  ipra_cases (lt_two_cases (unpack hk hi).andE₁) as [e,g]
  · ipra_rw [select_zero _ _ _ e,select_zero _ L R e] using [subst_isKron]
    exact kron_isKron _ _ _ _ _ _
  · ipra_rw [select_one _ _ _ g,select_one _ L R g] using [subst_isKron]
    exact kron_isKron _ _ _ _ _ _

#print axioms chart_integer
#print axioms rear_integer
#print axioms unchart_integer
#print axioms packet_kron

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
