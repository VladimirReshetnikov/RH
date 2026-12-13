import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorCompare

/-! A CM word with a fixed source determines the target rank
even when the primes agree. -/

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

open SpreadCodedTraceFamily (codedRealify_congr subst_codedRealify)

def decoded (p q u w : PTm n) :=
  codedRealify (readA (p*q) u w) (readB (p*q) u w) u

ipra_subst decoded [subst_codedRealify,subst_readA,subst_readB]

theorem decoded_at (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (x : Γ ⊢[PRAAx] maps s e p k q l X) :
    let N := width s e
    Γ ⊢[PRAAx] same (cleared s e p k q l X)
      (decoded p q (halfRank s e) (mapWord s e p k q l X)) N N := by
  have y := neighbor_similitude s e (prime_pos hp) hk (prime_pos hq) hl
    x.andE₁ x.andE₂.andE₁ x.andE₂.andE₂
  have z := unpack_pair s e (Common.one_le_mul _ _ (prime_pos hp) (prime_pos hq))
    y.andE₁ y.andE₂.andE₁ y.andE₂.andE₂.andE₂
  exact chain y.andE₂.andE₂.andE₁ (flip (codedRealify_congr z.andE₁ z.andE₂))

theorem word_same (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (hi : Γ ⊢[PRAAx] le i (halfRank s e))
    (x : Γ ⊢[PRAAx] maps s e p k q l X) (y : Γ ⊢[PRAAx] maps s e p k q i Y)
    (d : Γ ⊢[PRAAx] mapWord s e p k q l X ≐ mapWord s e p k q i Y) :
    Γ ⊢[PRAAx] same (between s e p k q l X) (between s e p k q i Y) (width s e) (width s e) := by
  have a := decoded_at s e hp hk hq hl x
  ipra_rw [d] at a using [subst_same,subst_decoded]
  exact unscale_both (Common.one_le_mul _ _ (prime_pos hp) (prime_pos hq))
    (rightMap_canonical _ _ _ _ _) (rightMap_canonical _ _ _ _ _)
    (chain a (flip (decoded_at s e hp hk hq hi y)))

theorem word_rank (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (hi : Γ ⊢[PRAAx] le i (halfRank s e))
    (x : Γ ⊢[PRAAx] isometry s e p k q l X Y) (z : Γ ⊢[PRAAx] isometry s e p k q i J H)
    (d : Γ ⊢[PRAAx] mapWord s e p k q l X ≐ mapWord s e p k q i J) :
    Γ ⊢[PRAAx] l ≐ i := by
  have t := word_same s e hp hk hq hl hi x.andE₁ z.andE₁ d
  exact le_antisymm (rank_order s e hq hl (common_target s e hp hk hq hi x z.andE₁ t))
    (rank_order s e hq hi (common_target s e hp hk hq hl z x.andE₁ (flip t)))

#print axioms decoded_at
#print axioms word_same
#print axioms word_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
