import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorWord

/-! Index the images of all target ranks by a common CM word. -/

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




def code (s e p k q l i : PTm n) :=
  mapWord s e p k q l (forward s e p k q l i)

ipra_subst code [subst_mapWord,subst_forward]

theorem code_lt (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (a : Γ ⊢[PRAAx] lt i (isoCount s e p k q l)) :
    Γ ⊢[PRAAx] lt (code s e p k q l i) (volume (p*q) (halfRank s e)) :=
  (map_word s e hp hk hq hl (iso_sound s e hp hk hq hl a).andE₁).andE₁

theorem code_same (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (a : Γ ⊢[PRAAx] lt i (isoCount s e p k q l)) (b : Γ ⊢[PRAAx] lt j (isoCount s e p k q l))
    (d : Γ ⊢[PRAAx] code s e p k q l i ≐ code s e p k q l j) : Γ ⊢[PRAAx] i ≐ j := by
  have x := (map_word s e hp hk hq hl (iso_sound s e hp hk hq hl a).andE₁).andE₂.andE₂
  have y := (map_word s e hp hk hq hl (iso_sound s e hp hk hq hl b).andE₁).andE₂.andE₂
  unfold code at d
  ipra_rw [d] at x using [subst_same,subst_candidate]
  exact iso_unique s e hp hk hq hl a b (chain (flip x) y)

theorem code_unique (s e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (hu : Γ ⊢[PRAAx] le u (halfRank s e))
    (a : Γ ⊢[PRAAx] lt i (isoCount s e p k q l)) (b : Γ ⊢[PRAAx] lt j (isoCount s e p k q u))
    (d : Γ ⊢[PRAAx] code s e p k q l i ≐ code s e p k q u j) :
    Γ ⊢[PRAAx] l ≐ u ⋏ i ≐ j := by
  have t := word_rank s e hp hk hq hl hu (iso_sound s e hp hk hq hl a)
    (iso_sound s e hp hk hq hu b) d
  ipra_rw [← t] at b using [subst_isoCount]
  ipra_rw [← t] at d using [subst_code]
  exact .andI t (code_same s e hp hk hq hl a b d)

#print axioms code_lt
#print axioms code_same
#print axioms code_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
