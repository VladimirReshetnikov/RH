import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryBlock

/-! Convert the local split support into ordinary integrality of the
neighbor. Fixed pairs are unchanged. On the other pairs each factor
can consume at most one of the two available powers of p. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCell (isIntCell_div_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (subst_adjoint)
open SpreadMatrixTrace (subst_same)
open GaussianRationalHorner (qmul subst_qmul subst_qadd subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qmul_congr)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalFiberVandermonde (subst_table subst_delta)
open GaussianRationalConjugation (point_one)
open SpreadCodedCyclotomicGramInverse (subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

variable {a b x y r : PTm n} {L R H K T : PTm n}
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadNeighborTraceForm (subst_pull)
open SpreadNeighborSplitWeak (model modelRow supported subst_supported)
open SpreadCodedPAdicIntegrality
open SpreadNeighborSplitWeak (neighbor)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open SpreadNeighborSplitWeak (factor)
open SpreadCodedLatticeGeometry (splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail)

open SpreadNeighborSplitWeak (lose_one fixed_product scaled subst_scaled subst_model subst_modelRow)
open SpreadCodedLatticeGeometry (pull_diagSplit_at)
open SpreadCodedTowerHenselSeed (point_naturalPoint point_ofGaussian_oneCode)

theorem rescale_once (i k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] isIntCell x) (h : Γ ⊢[PRAAx] qDivisible p (succ r) x) :
    Γ ⊢[PRAAx] isIntCell (qmul (factor p k i) x) := by
  refine .orE (lt_or_le i k) ?_ (.orE (lt_or_le i (k+k)) ?_ ?_)
  · exact isIntCell_congr (qmul_congr (splitDiagVal_lt _ _ _ _ _ Prf.hyp0) (.eqRefl _)).eqSymm
      (isIntCell_qmul (isIntCell_natural p) hg.wk)
  · refine isIntCell_congr (qmul_congr (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)
      (.eqRefl _)).eqSymm (isIntCell_div_prime hp.wk.wk hg.wk.wk ?_)
    exact qDivisible_mono hp.wk.wk (by ipra_le!) h.wk.wk
  · exact isIntCell_congr (qmul_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0) (.eqRefl _)).eqSymm
      (isIntCell_qmul isIntCell_qone hg.wk.wk)

theorem rescale_twice (hp : Γ ⊢[PRAAx] prime p) (hg : Γ ⊢[PRAAx] isIntCell x)
    (h : Γ ⊢[PRAAx] supported p r k i j x)
    (hz : Γ ⊢[PRAAx] y ≐ qmul (factor p k i) (qmul x (factor p k j))) :
    Γ ⊢[PRAAx] isIntCell y := by
  refine .orE h ?_ ?_
  · have pair := fixed_product (le_trans (le_succ_self one) hp.andE₁.wk)
      (k := k) (i := i) (j := j) Prf.hyp0
    have eq := (hz.wk.eqTrans (commute_nested _ _ _)).eqTrans (qmul_congr (.eqRefl x) pair)
    exact isIntCell_congr eq.eqSymm (isIntCell_qmul hg.wk isIntCell_qone)
  · have t : (qDivisible p (succ (succ r)) x :: Γ) ⊢[PRAAx] qDivisible p (succ (succ r)) x :=
      Prf.hyp0
    exact isIntCell_congr
      (hz.wk.eqTrans (qmul_congr (.eqRefl _) (qmul_commutative _ _))).eqSymm
      (rescale_once i k hp.wk (rescale_once j k hp.wk hg.wk t) (lose_one hp.wk t))

private theorem read_support (h : Γ ⊢[PRAAx] model p r k A u)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] supported p r k i j (cell A i j) := by
  have row : Γ ⊢[PRAAx] modelRow p r k A u i := by
    ipra_elim h at i with [hi] using [model, subst_modelRow]
  ipra_elim row at j with [hj] using [modelRow, subst_supported, subst_cell]

theorem scaled_integer (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] integerCells A u) (h : Γ ⊢[PRAAx] model p r k A u) :
    Γ ⊢[PRAAx] integerCells (scaled p k A u) u := by
  unfold integerCells integerRow
  ipra_enter [hi, hj] with [hp, hg, h]
    using [subst_prime, subst_integerCells, subst_model, subst_isIntCell, subst_cell, subst_scaled]
  refine rescale_twice hp (integerCells_at hg hi hj) (read_support h hi hj) ?_
  exact pull_diagSplit_at (point_naturalPoint _)
      (point_ofGaussian_oneCode (le_trans (le_succ_self one) hp.andE₁)) point_one hi hj

#print axioms rescale_once
#print axioms rescale_twice
#print axioms scaled_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
