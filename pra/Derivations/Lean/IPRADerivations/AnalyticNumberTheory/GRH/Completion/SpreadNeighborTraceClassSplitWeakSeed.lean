import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWeakSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWeakTower

/-!
# Seeding a split neighbor by an inverse chart

An adapted Gram form supported on the split pairing modulo p^(m+2)
returns to the original form modulo p^m under the inverse chart.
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
open GaussianRationalMetric (qsub)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedTowerHenselSeed (point_naturalPoint point_ofGaussian_oneCode)
open SpreadOrthogonalProjector (adjoint)
open SpreadMatrixTrace (same chain pre flip)
open SpreadCodedSplitNeighborDeterminant (coded_isometry_symm)

def modelRow (p m k G N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ supported (Syn.shift p) (Syn.shift m)
    (Syn.shift k) (Syn.shift i) (var 0) (cell (Syn.shift G) (Syn.shift i) (var 0)))

def model (p m k G N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ modelRow (Syn.shift p) (Syn.shift m)
    (Syn.shift k) (Syn.shift G) (Syn.shift N) (var 0))

ipra_subst modelRow [Syn.subst_shift, Syn.shift_subst, subst_supported, subst_cell]
ipra_subst model [Syn.subst_shift, Syn.shift_subst, subst_modelRow]

theorem model_at {p m k G N i j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] model p m k G N)
    (hc : Γ ⊢[PRAAx] canonicalCells G N N) (hg : Γ ⊢[PRAAx] matIntegral p G N N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let z := cell (scaled p k G N) i j
    Γ ⊢[PRAAx] qIntegral p z ⋏ qDivisible p m (qsub z (cell G i j)) := by
  have hr : Γ ⊢[PRAAx] modelRow p m k G N i := by
    ipra_elim h at i with [hi] using [model, subst_modelRow]
  have hs : Γ ⊢[PRAAx] supported p m k i j (cell G i j) := by
    ipra_elim hr at j with [hj] using [modelRow, subst_supported, subst_cell]
  exact supported_entry hp (canonical_at hc hi hj) (matDivisible_at hg hi hj) hs
    (pull_diagSplit_at (point_naturalPoint p)
      (point_ofGaussian_oneCode (le_trans (le_succ_self one) hp.andE₁)) point_one hi hj)

theorem model_precision {p m k G N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] model p m k G N)
    (hc : Γ ⊢[PRAAx] canonicalCells G N N) (hg : Γ ⊢[PRAAx] matIntegral p G N N) :
    let G' := scaled p k G N
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ matDivisible p m (matSub G' G N N) N N := by
  refine .andI ?_ ?_
  · unfold matIntegral matDivisible matDivisibleRow
    ipra_enter [hi, hj] with [hp, h, hc, hg]
      using [subst_prime, subst_model, subst_canonicalCells, subst_matIntegral, subst_scaled]
    exact (model_at hp h hc hg hi hj).andE₁
  · unfold matDivisible matDivisibleRow
    ipra_enter [hi, hj] with [hp, h, hc, hg]
      using [subst_prime, subst_model, subst_canonicalCells, subst_matIntegral,
        subst_matSub, subst_scaled]
    exact qDivisible_congr _ _ (matSub_at _ _ _ _ _ _ hi hj).eqSymm
      (model_at hp h hc hg hi hj).andE₂

theorem transfer {p m G G' F K N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] matIntegral p F N N)
    (hg : Γ ⊢[PRAAx] matDivisible p m (matSub G' G N N) N N)
    (h : Γ ⊢[PRAAx] same (pull G F N) K N N) :
    Γ ⊢[PRAAx] matDivisible p m (matSub (pull G' F N) K N N) N N := by
  have d := matDivisible_congr_exp (add_zero m) (matDivisible_rightMap hp hg hf)
  have e := matDivisible_congr_exp (zero_add m)
    (matDivisible_rightMap hp (matDivisible_adjoint hp hf) d)
  have r := chain (pre (adjoint F N N) N (rightMap_sub_left (Γ := Γ) G' G F N N N))
    (rightMap_sub_right _ _ _ _ _ _)
  exact matDivisible_of_same (flip (chain r (matSub_congr (same_refl _ _ _) h))) e

/-- An exact inverse of the local chart is a seed for the *scaled* metric. -/
theorem seed {p m k K U F N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] canonicalCells K N N) (ht : Γ ⊢[PRAAx] matIntegral p K N N)
    (hu : Γ ⊢[PRAAx] matIntegral p U N N) (hf : Γ ⊢[PRAAx] matIntegral p F N N)
    (inv : Γ ⊢[PRAAx] same (rightMap U F N N N) (matId N) N N)
    (h : Γ ⊢[PRAAx] model p m k (pull K U N) N) :
    let G' := scaled p k (pull K U N) N
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ matDivisible p m (matSub (pull G' F N) K N N) N N := by
  have g := model_precision hp h (rightMap_canonical _ _ _ _ _) (matIntegral_pull hp ht hu)
  exact .andI g.andE₁ (transfer hp hf g.andE₂
    (coded_isometry_symm K _ U F N hc (same_refl _ _ _) inv))

#print axioms seed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak
