import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWeakEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedTowerHenselSeed

/-!
# Integral split neighbors in an adapted basis

The split block test is imposed in adapted coordinates. The leading and
middle isotropic directions are allowed a perfect pairing modulo p.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalSyntheticDivision (qone qmul_congr subst_qone)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianRationalNaturalScale (naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedLatticeGeometry

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalConjugation (point_one)
open SpreadCodedTowerHenselSeed (point_naturalPoint point_ofGaussian_oneCode)

def blockRow (p k G N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    blocks (Syn.shift p) (Syn.shift k) (Syn.shift i) (var 0)
      (cell (Syn.shift G) (Syn.shift i) (var 0)))

def adapted (p k G N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    blockRow (Syn.shift p) (Syn.shift k) (Syn.shift G) (Syn.shift N) (var 0))

ipra_subst blockRow [Syn.subst_shift, Syn.shift_subst, subst_blocks, subst_cell]
ipra_subst adapted [Syn.subst_shift, Syn.shift_subst, subst_blockRow]

theorem read_blocks {p k G N i j : PTm n} (h : Γ ⊢[PRAAx] adapted p k G N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] blocks p k i j (cell G i j) := by
  have hr : Γ ⊢[PRAAx] blockRow p k G N i := by
    ipra_elim h at i with [hi] using [adapted, subst_blockRow]
  ipra_elim hr at j with [hj] using [blockRow, subst_blocks, subst_cell]

private theorem strong_blocks {p k G N i j : PTm n}
    (h : Γ ⊢[PRAAx] splitNeighborForm p k G N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] blocks p k i j (cell G i j) := by
  have hr : Γ ⊢[PRAAx] splitBlockRow p k G N i := by
    ipra_elim h at i with [hi] using [splitNeighborForm, subst_splitBlockRow]
  have b : Γ ⊢[PRAAx] qIntegral p (cell G i j) ⋏ (middle k i ⟶ qDivisible p one (cell G i j)) ⋏
      (middle k j ⟶ qDivisible p one (cell G i j)) ⋏
      (middle k i ⟶ middle k j ⟶ qDivisible p two (cell G i j)) := by
    ipra_elim hr at j with [hj] using [splitBlockRow, subst_qIntegral,
      subst_qDivisible, subst_cell, middle]
  exact .andI b.andE₁ (.andI (.impI (.impI (.impE b.andE₂.andE₁.wk.wk Prf.hyp1)))
    (.andI (.impI (.impI (.impE b.andE₂.andE₂.andE₁.wk.wk Prf.hyp1))) b.andE₂.andE₂.andE₂))

/-- The earlier sufficient condition remains usable by all clients. -/
theorem of_split_neighbor {p k G N : PTm n}
    (h : Γ ⊢[PRAAx] splitNeighborForm p k G N) :
    Γ ⊢[PRAAx] adapted p k G N := by
  unfold adapted blockRow
  ipra_enter [hi, hj] with [h] using [subst_splitNeighborForm, subst_blocks]
  exact strong_blocks h hi hj

def scaled (p k G N : PTm n) : PTm n :=
  pull G (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N) N

ipra_subst scaled [subst_pull, subst_diagSplit, GaussianRationalNaturalScale.subst_naturalPoint,
  subst_qone]

theorem integral {p k G N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] adapted p k G N) :
    Γ ⊢[PRAAx] matIntegral p (scaled p k G N) N N := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, h] using [subst_prime, subst_adapted, subst_scaled]
  have read := pull_diagSplit_at (G := Syn.shift (Syn.shift G)) (k := Syn.shift (Syn.shift k))
    (point_naturalPoint (Syn.shift (Syn.shift p)))
    (point_ofGaussian_oneCode (le_trans (le_succ_self one) hp.andE₁)) point_one hi hj
  exact qDivisible_congr _ _ read.eqSymm (scaled_entry hp (read_blocks h hi hj))

#print axioms of_split_neighbor
#print axioms integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak
