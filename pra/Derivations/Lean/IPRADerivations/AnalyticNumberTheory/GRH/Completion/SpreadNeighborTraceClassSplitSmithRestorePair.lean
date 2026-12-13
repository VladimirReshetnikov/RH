import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithUndo
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithRestore

/-! Transport an integral CM similitude back to a map of neighbors.
The sole remaining arithmetic test for an integral map is
integrality in the two neighbor bases. -/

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
open SpreadCodedTraceFamily (omegaMat omegaMat_canonical codedRealify matZero matZero_canonical
  matZero_at codedTraceForm codedTraceForm_inj codedTraceForm_pull matScale_kron_right
  tower_lattice_eq_codedTraceForm tower_commute_of_two_forms codedRealify_of_commute_omegaMat
  okPull0 okPull1 okPull0_canonical okPull1_canonical unrealify0 unrealify1
  unrealify0_integer unrealify1_integer)
open SpreadNeighborSplitChart (residual)

variable {l : PTm n}

def restorePair (s e p k q l A B : PTm n) :=
  recover s e p k q l (codedRealify A B (halfRank s e))

theorem restore_traces (s e q l : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (x : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e))
    (y : Γ ⊢[PRAAx] same (pull (basePartner s e) X (width s e)) (basePartner s e)
      (width s e) (width s e)) :
    let N := width s e
    let D := transport (inbound s e p k) X (outbound s e q l) N
    Γ ⊢[PRAAx] same (pull (form s e p k) D N) (form s e q l) N N ⋏
      same (pull (partner s e p k) D N) (partner s e q l) N N := by
  intro N D
  have b := chain (pull_congr (same_form s e p k) (same_refl (inbound s e p k) N N))
    (return_isometry s e hp hk)
  have v := same_refl (Γ := Γ) (outbound s e q l) N N
  have u := same_refl (Γ := Γ) X N N
  exact .andI (chain (transport_pull _ _ _ _ _) (pull_congr (chain (pull_congr b u) x) v))
    (chain (transport_pull _ _ _ _ _)
      (pull_congr (chain (pull_congr (partner_return s e hp hk) u) y) v))

theorem restore_pair (s e l : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] integerCells A (halfRank s e))
    (b : Γ ⊢[PRAAx] integerCells B (halfRank s e))
    (h : Γ ⊢[PRAAx] similitude s e (p*q) A B) :
    let N := width s e
    let D := restorePair s e p k q l A B
    Γ ⊢[PRAAx] same (pull (form s e p k) D N) (form s e q l) N N ⋏
      same (pull (partner s e p k) D N) (partner s e q l) N N := by
  have t := rational_cm s e (Common.one_le_mul _ _ hp hq) a b h
  exact restore_traces s e q l hp hk t.andE₁ t.andE₂

theorem recovered_pair (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (x : Γ ⊢[PRAAx] integerCells X (width s e))
    (h : Γ ⊢[PRAAx] same (pull (form s e p k) X (width s e)) (form s e q l) (width s e) (width s e))
    (u : Γ ⊢[PRAAx] same (pull (partner s e p k) X (width s e)) (partner s e q l)
      (width s e) (width s e)) :
    let W := halfRank s e
    let N := width s e
    let U := cleared s e p k q l X
    Γ ⊢[PRAAx] same (restorePair s e p k q l (unrealify0 U W) (unrealify1 U W)) X N N := by
  have v := (neighbor_similitude s e hp hk hq hl x h u).andE₂.andE₂.andE₁
  exact chain (transport_mid _ _ (matScale_congr (.eqRefl _) (flip v)))
    (recover_cleared s e hp hk hq hl (integer_canonical x))

#print axioms restore_traces
#print axioms restore_pair
#print axioms recovered_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
