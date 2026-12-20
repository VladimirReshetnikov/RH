import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithMarkedInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixTransport

/-! Express a map between any two ordinary Smith neighbors in the
original coordinates. The two chart sizes need not agree. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (transport transport_pull transport_integer)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain subst_same)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open SpreadNeighborTraceForm (pull)
open SpreadCodedKroneckerDeterminant (integerCells subst_integerCells)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c p k q j i : PTm n}

def between (s e p k q l X : PTm n) :=
  transport (outbound s e p k) X (inbound s e q l) (width s e)

variable {l : PTm n}

theorem between_integer (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (x : Γ ⊢[PRAAx] integerCells X (width s e)) :
    let N := width s e
    Γ ⊢[PRAAx] integerCells (matScale (naturalPoint (p*q)) (between s e p k q l X) N N) N :=
  transport_integer (cleared_bases s e hp hk).andE₁ x (cleared_bases s e hq hl).andE₂

theorem between_first (s e p k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (x : Γ ⊢[PRAAx] same (pull (form s e p k) X (width s e)) (form s e q l) (width s e) (width s e)) :
    let N := width s e
    Γ ⊢[PRAAx] same (pull (towerLattice s e) (between s e p k q l X) N) (towerLattice s e) N N := by
  intro N
  have back := chain (pull_congr (same_form s e q l) (same_refl (inbound s e q l) N N))
    (return_isometry s e hq hl)
  exact chain (transport_pull _ _ _ _ _) (chain (pull_congr x (same_refl _ _ _)) back)

theorem between_second (s e p k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (x : Γ ⊢[PRAAx] same (pull (partner s e p k) X (width s e)) (partner s e q l) (width s e) (width s e)) :
    let N := width s e
    Γ ⊢[PRAAx] same (pull (basePartner s e) (between s e p k q l X) N) (basePartner s e) N N :=
  chain (transport_pull _ _ _ _ _)
    (chain (pull_congr x (same_refl _ _ _)) (partner_return s e hq hl))

#print axioms between_integer
#print axioms between_first
#print axioms between_second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
