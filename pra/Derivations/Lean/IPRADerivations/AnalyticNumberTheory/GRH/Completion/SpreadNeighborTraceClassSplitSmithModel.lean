import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPackets

/-! On interleaving the two packet bases, the mixed pairing is
still restricted to matching digits. Obtain the split model at any
admissible rank. -/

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
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborSplitWeak (model modelRow supported subst_supported fixed)
open SpreadCodedPAdicIntegrality
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells)

theorem chart_value (X L R : PTm n) (h : Γ ⊢[PRAAx] isKron T A B two two u u)
    (hk : Γ ⊢[PRAAx] le k u) (hi : Γ ⊢[PRAAx] lt i (two*u)) (hj : Γ ⊢[PRAAx] lt j (two*u)) :
    let P := pull T (chart X L R u k) (two*u)
    let Q := pairFrame B (select (side u k i) L R) (select (side u k j) L R) u
    Γ ⊢[PRAAx] cell P i j ≐ qmul (cell (pull A X two) (side u k i) (side u k j))
      (cell Q (digit u k i) (digit u k j)) := by
  have t := pairing_tensor h (packet_kron X L R hi hk) (packet_kron X L R hj hk)
  have a := unpack hk hi
  have b := unpack hk hj
  exact (select_pull T hi hj (index_lt hk hi) (index_lt hk hj)
    (front_col _ _ _ hi) (front_col _ _ _ hj)).eqTrans
    (isKron_read t a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁)

theorem model_of_bases (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k u)
    (ht : Γ ⊢[PRAAx] isKron T A B two two u u)
    (hb : Γ ⊢[PRAAx] matIntegral p B u u) (hB : Γ ⊢[PRAAx] same (adjoint B u u) B u u)
    (a : Γ ⊢[PRAAx] integerCells L u) (b : Γ ⊢[PRAAx] integerCells R u)
    (d : Γ ⊢[PRAAx] diagonalOnly (pairFrame B L R u) u)
    (hz : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell (pull A X two) zero zero))
    (ho : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell (pull A X two) one one)) :
    Γ ⊢[PRAAx] model p r k (pull T (chart X L R u k) (two*u)) (two*u) := by
  have hl := matIntegral_of_integerCells hp a
  have hr := matIntegral_of_integerCells hp b
  have t := diagonal_reverse hB (integer_canonical a) d
  unfold model modelRow
  ipra_enter [hi,hj] with [hp,hk,ht,hb,hl,hr,d,t,hz,ho] using
    [subst_prime,subst_supported,subst_cell,subst_pull,subst_chart,subst_pairFrame,
     subst_isKron,subst_matIntegral,subst_diagonalOnly,subst_qDivisible]
  ipra_scope [i,j] sh Δ shifting [X,L,R]
  have l := unpack hk hi
  have g := unpack hk hj
  have v := chart_value X' L' R' ht hk hi hj
  ipra_rw [v] using [subst_supported]
  exact blocks hp hk hb hl hr d t hz ho l.andE₁ l.andE₂.andE₁
    g.andE₁ g.andE₂.andE₁ l.andE₂.andE₂ g.andE₂.andE₂

#print axioms chart_value
#print axioms model_of_bases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
