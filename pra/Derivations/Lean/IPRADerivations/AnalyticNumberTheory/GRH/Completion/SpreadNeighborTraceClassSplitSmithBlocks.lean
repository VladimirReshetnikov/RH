import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSupport

/-! The same-packet entries use the two highly divisible binary
norms. The mixed entries use the paired diagonal support. -/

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

theorem integer_canonical (h : Γ ⊢[PRAAx] integerCells L u) :
    Γ ⊢[PRAAx] canonicalCells L u u := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] with [h] using [subst_integerCells]
  exact canonical_congr (eq_signed_of_isIntCell (integerCells_at h hi hj))
    (SourceCoefficientReductionSignedScalar.signed_canonical _ _)

private theorem oriented (hk : Γ ⊢[PRAAx] le k u)
    (l : Γ ⊢[PRAAx] place u k zero x ≐ i) (r : Γ ⊢[PRAAx] place u k one y ≐ j) :
    Γ ⊢[PRAAx] x ≐ y ⟶ fixed k i j :=
  .impI (place_pair hk.wk l.wk ((place_congr _ _ (.eqRefl _) Prf.hyp0).eqTrans r.wk))

theorem blocks (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k u)
    (hb : Γ ⊢[PRAAx] matIntegral p B u u)
    (hl : Γ ⊢[PRAAx] matIntegral p L u u) (hr : Γ ⊢[PRAAx] matIntegral p R u u)
    (d : Γ ⊢[PRAAx] diagonalOnly (pairFrame B L R u) u)
    (t : Γ ⊢[PRAAx] diagonalOnly (pairFrame B R L u) u)
    (hz : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell A zero zero))
    (ho : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell A one one))
    (ha : Γ ⊢[PRAAx] lt a two) (hx : Γ ⊢[PRAAx] lt x u)
    (hb' : Γ ⊢[PRAAx] lt b two) (hy : Γ ⊢[PRAAx] lt y u)
    (l : Γ ⊢[PRAAx] place u k a x ≐ i) (g : Γ ⊢[PRAAx] place u k b y ≐ j) :
    Γ ⊢[PRAAx] supported p r k i j (qmul (cell A a b)
      (cell (pairFrame B (select a L R) (select b L R) u) x y)) := by
  ipra_cases (lt_two_cases ha) as [z,o] with [hp,hk,hb,hl,hr,d,t,hz,ho,hx,hy,hb',l,g]
  · have f := (place_congr _ _ z.eqSymm (.eqRefl _)).eqTrans l
    ipra_rw [select_zero _ _ _ z,z] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
    ipra_cases (lt_two_cases hb') as [v,w] with [hp,hk,hb,hl,d,hz,hx,hy,f,g]
    · ipra_rw [select_zero _ _ _ v,v] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
      exact same_packet hp hb hl hx hy hz
    · have b₁ := (place_congr _ _ w.eqSymm (.eqRefl _)).eqTrans g
      ipra_rw [select_one _ _ _ w] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
      exact support_of_diagonal hp hx hy (oriented hk f b₁) d
  · have f := (place_congr _ _ o.eqSymm (.eqRefl _)).eqTrans l
    ipra_rw [select_one _ _ _ o,o] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
    ipra_cases (lt_two_cases hb') as [v,w] with [hp,hk,hb,hr,t,ho,hx,hy,f,g]
    · have b₀ := (place_congr _ _ v.eqSymm (.eqRefl _)).eqTrans g
      ipra_rw [select_zero _ _ _ v] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
      exact support_of_diagonal hp hx hy (.impI (fixed_swap ((oriented hk b₀ f).wk.impE Prf.hyp0.eqSymm))) t
    · ipra_rw [select_one _ _ _ w,w] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
      exact same_packet hp hb hr hx hy ho

#print axioms integer_canonical
#print axioms blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
