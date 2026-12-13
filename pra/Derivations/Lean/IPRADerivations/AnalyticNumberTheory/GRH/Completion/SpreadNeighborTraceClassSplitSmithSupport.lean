import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDiagonal

/-! A diagonal mixed pairing gives support in either orientation.
Conjugation exchanges the two orientations because the middle form
is Hermitian. -/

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
open SpreadMatrixTrace (assoc reverse_product)
open GaussianRationalSyntheticDivision (qmul_zero_right)
open private eq_or_ne_nat from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeUnit

theorem exchange (h : Γ ⊢[PRAAx] same (adjoint B u u) B u u)
    (l : Γ ⊢[PRAAx] canonicalCells L u u) (R : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (pairFrame B L R u) u u) (pairFrame B R L u) u u := by
  let A := adjoint L u u
  let D := adjoint R u u
  have m := chain (reverse_product B R u u u) (pre D u h)
  exact chain (reverse_product A (rightMap B R u u u) u u u)
    (chain (post _ _ m) (chain (pre _ _ (double_adjoint l)) (assoc D B L u u u u)))

theorem diagonal_reverse (h : Γ ⊢[PRAAx] same (adjoint B u u) B u u)
    (l : Γ ⊢[PRAAx] canonicalCells L u u)
    (d : Γ ⊢[PRAAx] diagonalOnly (pairFrame B L R u) u) :
    Γ ⊢[PRAAx] diagonalOnly (pairFrame B R L u) u := by
  have w := exchange h l R
  unfold diagonalOnly apartRow
  ipra_enter [hi,hj,ne] with [w,d] using [subst_same,subst_cell,subst_pairFrame,subst_diagonalOnly]
  have v := diagonal_at d hj hi (.impI (ne.wk.impE Prf.hyp0.eqSymm))
  exact (read w hi hj).eqSymm.eqTrans ((adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr v).eqTrans point_zero))

theorem support_of_diagonal (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] lt x u)
    (hy : Γ ⊢[PRAAx] lt y u) (f : Γ ⊢[PRAAx] x ≐ y ⟶ fixed k i j)
    (h : Γ ⊢[PRAAx] diagonalOnly A u) :
    Γ ⊢[PRAAx] supported p r k i j (qmul w (cell A x y)) := by
  ipra_cases (eq_or_ne_nat x y) as [yes,no] with [hp,hx,hy,f,h]
  · exact .orI₁ (f.impE yes)
  · have z := (qmul_congr (.eqRefl w) (diagonal_at h hx hy no)).eqTrans (qmul_zero_right _)
    exact .orI₂ (qDivisible_congr _ _ z.eqSymm (qDivisible_qzero _ _ hp))

#print axioms exchange
#print axioms diagonal_reverse
#print axioms support_of_diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
