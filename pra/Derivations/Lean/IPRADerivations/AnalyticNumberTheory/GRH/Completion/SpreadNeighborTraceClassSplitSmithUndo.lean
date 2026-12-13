import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDescale

/-! Recover the original matrix from both of its ambient sides.
Only the inverse relations of the two transitions are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc read subst_same)
open SpreadNeighborSplitChart (halfRank progression)
open SpreadNeighborSplitWeak (width modulus)
open SpreadNeighborTraceForm (pull compose)
open SpreadCodedKroneckerDeterminant (integerCells integerRow integerCells_at isIntCell_congr
  subst_integerCells subst_isIntCell isIntCell_natural isIntCell_qmul isIntCell_qone)
open SpreadCodedTowerHenselSeed (towerLatticeInv point_naturalPoint qmul_naturalPoint_ofGaussian_oneCode)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadOrthogonalProjector (adjoint)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c p k q j i : PTm n}


theorem transport_mid (U V : PTm n) (h : Γ ⊢[PRAAx] same X Y N N) :
    Γ ⊢[PRAAx] same (transport U X V N) (transport U Y V N) N N :=
  pre U N (post V N h)

theorem transport_roundtrip (left : Γ ⊢[PRAAx] same (rightMap A B N N N) (matId N) N N)
    (right : Γ ⊢[PRAAx] same (rightMap E F N N N) (matId N) N N)
    (h : Γ ⊢[PRAAx] canonicalCells X N N) :
    Γ ⊢[PRAAx] same (transport A (transport B X E N) F N) X N N := by
  let D := rightMap X E N N N
  have v := chain (assoc X E F N N N N) (chain (pre X N right) (rightMap_id_right _ _ _ h))
  have u := chain (flip (assoc A B X N N N N))
    (chain (post X N left) (rightMap_id_left _ _ _ h))
  exact chain (pre A N (chain (assoc B D F N N N N) (pre B N v))) u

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

#print axioms transport_mid
#print axioms transport_roundtrip
#print axioms recover_cleared
#print axioms cleared_recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
