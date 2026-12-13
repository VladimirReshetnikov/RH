import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorLeft
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorScale

/-! The source prime divides any denominator clearing the imaginary
block of the forward CM map. The source packet has positive rank here. -/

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
open SpreadCodedPAdicIntegrality (matDivisible matDivisible_at matDivisible_of_same matDivisibleBit
  matDivisible_of_bit subst_matDivisible subst_matDivisibleBit)

theorem source_forced (s e : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (pos : Γ ⊢[PRAAx] lt zero k) (h : Γ ⊢[PRAAx] isometry s e p k q l X Y)
    (g : Γ ⊢[PRAAx] integerCells (clearMap (outbound s e q l) a (width s e)) (width s e))
    (f : Γ ⊢[PRAAx] integerCells (clearMap (inbound s e q l) c (width s e)) (width s e))
    (b : Γ ⊢[PRAAx] integerCells (imag s e p k q l X c) (halfRank s e)) :
    Γ ⊢[PRAAx] dvd p (c*a) := by
  let N := width s e
  let M := between s e p k q l X
  have d := cleared_real s e c (rightMap_canonical _ _ _ _ _)
    (between_first s e p k hq hl h.andE₁.andE₂.andE₁) (between_second s e p k hq hl h.andE₁.andE₂.andE₂)
  have y := transport_pull (inverse_transition s e hp hk).andE₂ h.andE₁.andE₁ f
  have t := inbound_integral s e hp hk (unrealify0_canonical (matScale_canonical _ M N N)) b d y
  exact outbound_dvd s e hp hk pos (transport_return (inverse_transition s e hq hl).andE₂
    h.andE₂.andE₂.andE₁ (rightMap_canonical _ _ _ _ _) h.andE₁.andE₁ h.andE₂.andE₁.andE₁ g t)

theorem source_divides (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (ne : Γ ⊢[PRAAx] neg (q ≐ p)) (pos : Γ ⊢[PRAAx] lt zero k)
    (h : Γ ⊢[PRAAx] isometry s e p k q l X Y)
    (b : Γ ⊢[PRAAx] integerCells (imag s e p k q l X c) (halfRank s e)) :
    Γ ⊢[PRAAx] dvd p c := by
  have g := cleared_bases s e (prime_pos hq) hl
  have d := source_forced s e (prime_pos hp) hk (prime_pos hq) hl pos h g.andE₁
    (clear_again c g.andE₂) (imag_more q s e p k q l X b)
  have u := source_prime hq hp (.impI (ne.wk.impE Prf.hyp0.eqSymm))
  exact strip_prime hp u (strip_prime hp u (dvd_congr (mul_comm _ _) d))

theorem source_primitive (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (ne : Γ ⊢[PRAAx] neg (q ≐ p)) (pos : Γ ⊢[PRAAx] lt zero k)
    (h : Γ ⊢[PRAAx] isometry s e p k q l X Y) :
    Γ ⊢[PRAAx] neg (matDivisible p one (imag s e p k q l X (p*q)) (halfRank s e) (halfRank s e)) := by
  have g := unrealify1_integer (between_integer s e (prime_pos hp) hk (prime_pos hq) hl h.andE₁.andE₁)
  have u := source_prime hq hp (.impI (ne.wk.impE Prf.hyp0.eqSymm))
  exact .impI (u.wk.impE
    (source_divides s e hp.wk hk.wk hq.wk hl.wk ne.wk pos.wk h.wk
      (cancel_imag s e p k q l X hp.wk g.wk Prf.hyp0)))

#print axioms source_forced
#print axioms source_divides
#print axioms source_primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
