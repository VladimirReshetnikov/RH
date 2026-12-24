import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.PrimeDivisibility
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
open GaussianIntegerCells (integerCells_congr_same)
open GaussianMatrixTransport (clear_integer clear_again)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianRationalHorner (subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalNaturalScale (subst_naturalPoint)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (subst_same)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart
open SpreadCodedLatticeGeometry (subst_diagSplit subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}


theorem imag_more (a : PTm n) (s e p k q l X : PTm n)
    (h : Γ ⊢[PRAAx] integerCells (imag s e p k q l X c) (halfRank s e)) :
    Γ ⊢[PRAAx] integerCells (imag s e p k q l X (a*c)) (halfRank s e) :=
  integerCells_congr_same (extract_clear _ _ _ _) (clear_integer a h)

export LeanProofs.IPRA.AnalyticNumberTheory.Primes (strip_prime source_prime prime_pos)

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
