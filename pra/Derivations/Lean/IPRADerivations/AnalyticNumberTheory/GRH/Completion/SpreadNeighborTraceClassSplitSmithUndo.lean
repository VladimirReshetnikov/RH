import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSimilitude

/-! Recover the original matrix from both of its ambient sides.
Only the inverse relations of the two transitions are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport
  (divideMap divide_clear clear_divide transport transport_mid transport_roundtrip)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalNaturalScale (subst_naturalPoint)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain subst_same)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open SpreadCodedKroneckerDeterminant (subst_integerCells)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c p k q j i : PTm n}

def recover (s e p k q l U : PTm n) :=
  let N := width s e
  transport (inbound s e p k) (divideMap U (p*q) N) (outbound s e q l) N

variable {l : PTm n}

theorem recover_cleared (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (x : Γ ⊢[PRAAx] canonicalCells X (width s e) (width s e)) :
    let N := width s e
    Γ ⊢[PRAAx] same (recover s e p k q l (cleared s e p k q l X)) X N N := by
  have a := transport_roundtrip (inverse_transition s e hp hk).andE₂
    (inverse_transition s e hq hl).andE₂ x
  exact chain (transport_mid _ _ (divide_clear (Common.one_le_mul _ _ hp hq)
    (rightMap_canonical _ _ _ _ _))) a

theorem cleared_recover (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (x : Γ ⊢[PRAAx] canonicalCells X (width s e) (width s e)) :
    let N := width s e
    Γ ⊢[PRAAx] same (cleared s e p k q l (recover s e p k q l X)) X N N :=
  chain (matScale_congr (.eqRefl _) (transport_roundtrip (inverse_transition s e hp hk).andE₁
    (inverse_transition s e hq hl).andE₁ (matScale_canonical _ _ _ _)))
      (clear_divide (Common.one_le_mul _ _ hp hq) x)

#print axioms recover_cleared
#print axioms cleared_recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
