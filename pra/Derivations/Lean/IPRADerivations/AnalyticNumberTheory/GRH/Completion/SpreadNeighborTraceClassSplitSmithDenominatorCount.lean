import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorZero

/-! The algebraic Smith list at a prime at most eighteen contains
at least two classes. For distinct primes of product at most eighteen,
neither list covers the other. These tests require no split-prime
progression. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}




theorem two_indices (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ne : Γ ⊢[PRAAx] neg (i ≐ j)) : Γ ⊢[PRAAx] le two N := by
  ipra_cases (le_total i j) as [h,g] with [hi,hj,ne]
  · have d := Order.lt_of_le_of_ne h ne
    exact le_trans (Common.succ_le_succ (le_trans (Common.one_le_succ _) d)) hj
  · have d := Order.lt_of_le_of_ne g (.impI (ne.wk.impE Prf.hyp0.eqSymm))
    exact le_trans (Common.succ_le_succ (le_trans (Common.one_le_succ _) d)) hi

theorem two_classes_of_nonrelation (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (h : Γ ⊢[PRAAx] neg (related s e p k p l)) : Γ ⊢[PRAAx] le two (classCount s e p) :=
  two_indices (class_complete s e hp hk).andE₁ (class_complete s e hp hl).andE₁
    (.impI (h.wk.impE ((class_criterion s e hp hk hl).andE₂.wk.impE Prf.hyp0)))

theorem two_classes (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (small : Γ ⊢[PRAAx] le p (num 18)) : Γ ⊢[PRAAx] le two (classCount s e p) :=
  two_classes_of_nonrelation s e hp (zero_le _) (half_pos s e)
    (base_separate s e hp hp (half_pos s e) (le_refl one) small)

theorem misses (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ne : Γ ⊢[PRAAx] neg (q ≐ p)) (small : Γ ⊢[PRAAx] le (p*q) (num 18)) :
    Γ ⊢[PRAAx] neg (included s e q p) := by
  refine .impI ?_
  have y := covered_rank s e hq.wk hp.wk (half_pos _ _) (Prf.hyp0 (φ := included s e q p))
  have t := related_symm s e hq.wk (half_pos _ _) hp.wk y.andE₁ y.andE₂
  exact (cross_separate s e hp.wk y.andE₁ hq.wk (half_pos _ _) ne.wk (le_refl one) small.wk).impE t

#print axioms two_indices
#print axioms two_classes_of_nonrelation
#print axioms two_classes
#print axioms misses

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
