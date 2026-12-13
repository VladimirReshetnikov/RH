import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorImag
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorClear

/-! A nonzero target rank forces the target prime to divide every
denominator of the imaginary block when the source has integral bases
at that prime. -/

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


open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer)

theorem imag_more (a : PTm n) (s e p k q l X : PTm n)
    (h : Γ ⊢[PRAAx] integerCells (imag s e p k q l X c) (halfRank s e)) :
    Γ ⊢[PRAAx] integerCells (imag s e p k q l X (a*c)) (halfRank s e) :=
  copy_cells (extract_clear _ _ _ _) (clear_integer a h)

theorem strip_prime (hq : Γ ⊢[PRAAx] prime q) (ne : Γ ⊢[PRAAx] neg (dvd q a))
    (d : Γ ⊢[PRAAx] dvd q (a*c)) : Γ ⊢[PRAAx] dvd q c :=
  .orE (euclid_lemma_at hq d) (.botE _ (ne.wk.impE Prf.hyp0)) Prf.hyp0

theorem source_prime (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ne : Γ ⊢[PRAAx] neg (q ≐ p)) : Γ ⊢[PRAAx] neg (dvd q p) :=
  .impI (ne.wk.impE (prime_eq_of_dvd hp.wk hq.andE₁.wk Prf.hyp0))

theorem prime_pos (hp : Γ ⊢[PRAAx] prime p) : Γ ⊢[PRAAx] le one p :=
  le_trans (le_succ_self one) hp.andE₁

theorem target_divides (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (ne : Γ ⊢[PRAAx] neg (q ≐ p)) (pos : Γ ⊢[PRAAx] lt zero l)
    (h : Γ ⊢[PRAAx] isometry s e p k q l X Y)
    (b : Γ ⊢[PRAAx] integerCells (imag s e p k q l X c) (halfRank s e)) :
    Γ ⊢[PRAAx] dvd q c := by
  have g := cleared_bases s e (prime_pos hp) hk
  have d := forced s e (prime_pos hp) hk (prime_pos hq) hl pos h g.andE₂
    (clear_again c g.andE₁) (imag_more p s e p k q l X b)
  have u := source_prime hp hq ne
  exact strip_prime hq u (strip_prime hq u d)

theorem base_divides (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (pos : Γ ⊢[PRAAx] lt zero l)
    (h : Γ ⊢[PRAAx] isometry s e p zero q l X Y)
    (b : Γ ⊢[PRAAx] integerCells (imag s e p zero q l X c) (halfRank s e)) :
    Γ ⊢[PRAAx] dvd q c := by
  have g := zero_bases (Γ := Γ) s e p
  have d := forced s e (prime_pos hp) (zero_le _) (prime_pos hq) hl pos h
    (clear_integer one g.andE₂) (clear_integer c g.andE₁) b
  exact dvd_congr (one_mul _) d

#print axioms imag_more
#print axioms strip_prime
#print axioms source_prime
#print axioms prime_pos
#print axioms target_divides
#print axioms base_divides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
