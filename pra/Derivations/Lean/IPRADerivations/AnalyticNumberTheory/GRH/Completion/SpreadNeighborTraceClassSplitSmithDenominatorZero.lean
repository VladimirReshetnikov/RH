import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorBound

/-! Rank zero cannot meet any positive rank at a prime q ≤ 18.
For two distinct primes the same obstruction applies to arbitrary
source rank if their product is at most eighteen. -/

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




open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_one_of_dvd_one)

theorem not_unit (hq : Γ ⊢[PRAAx] prime q) : Γ ⊢[PRAAx] neg (dvd q one) := by
  refine .impI ?_
  have e := eq_one_of_dvd_one (prime_eq_succ_pred hq.wk) (Prf.hyp0 (φ := dvd q one))
  exact lt_irrefl one _ (lt_congr (.eqRefl _) e hq.andE₁.wk)

theorem base_clear (s e p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (h : Γ ⊢[PRAAx] maps s e p zero q l X) :
    Γ ⊢[PRAAx] integerCells (clearMap (between s e p zero q l X) q (width s e)) (width s e) :=
  clear_pre (zero_bases _ _ _).andE₁ (clear_pre h.andE₁ (cleared_bases s e hq hl).andE₂)

theorem base_separate (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (pos : Γ ⊢[PRAAx] lt zero l)
    (small : Γ ⊢[PRAAx] le q (num 18)) :
    Γ ⊢[PRAAx] neg (related s e p zero q l) := by
  refine .impI ?_
  have h := iso_sound s e hp.wk (zero_le _) hq.wk hl.wk (i := zero)
    (Prf.hyp0 (φ := related s e p zero q l))
  have d := base_clear s e p (prime_pos hq.wk) hl.wk h.andE₁
  have f := short_imag s e p zero (prime_pos hq.wk) hl.wk (prime_pos hq.wk) small.wk h.andE₁ d
  exact (not_unit hq.wk).impE (base_divides s e hp.wk hq.wk hl.wk pos.wk h f)

theorem cross_separate (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (ne : Γ ⊢[PRAAx] neg (q ≐ p)) (pos : Γ ⊢[PRAAx] lt zero l)
    (small : Γ ⊢[PRAAx] le (p*q) (num 18)) :
    Γ ⊢[PRAAx] neg (related s e p k q l) := by
  refine .impI ?_
  have h := iso_sound s e hp.wk hk.wk hq.wk hl.wk (i := zero)
    (Prf.hyp0 (φ := related s e p k q l))
  have d := between_integer s e (prime_pos hp.wk) hk.wk (prime_pos hq.wk) hl.wk h.andE₁.andE₁
  have f := short_imag s e p k (prime_pos hq.wk) hl.wk
    (Common.one_le_mul _ _ (prime_pos hp.wk) (prime_pos hq.wk)) small.wk h.andE₁ d
  exact (not_unit hq.wk).impE (target_divides s e hp.wk hk.wk hq.wk hl.wk ne.wk pos.wk h f)

#print axioms not_unit
#print axioms base_clear
#print axioms base_separate
#print axioms cross_separate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
