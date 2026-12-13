import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClear

/-! Two powers of p clear the tested commutator, since it contains
one forward and one reverse transition. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc)
variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c : PTm n}
open SpreadNeighborSplitChart (halfRank progression tower_room above_disc)
open SpreadNeighborSplitWeak (width modulus seed change_chart)
open SpreadNeighborTraceForm (pull)
open SpreadCodedTraceFamily (omegaMat)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedPAdicIntegrality
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
variable {p k : PTm n}

open GaussianRationalNaturalScale (naturalPoint)
open SpreadCodedTraceFamily (omegaMat_integer)
open SpreadCodedKroneckerDeterminant (isIntCell_natural)
open SpreadCodedTowerHenselSeed (qIntegral_of_isIntCell)

private theorem raise_scale (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matIntegral p A N N) :
    Γ ⊢[PRAAx] matIntegral p (matScale (naturalPoint p) A N N) N N :=
  matDivisible_congr_exp (zero_add zero)
    (matDivisible_matScale hp (qIntegral_of_isIntCell hp (isIntCell_natural p)) h)

private theorem scaled_left (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] matIntegral p (matScale c (matScale c A N N) N N) N N)
    (b : Γ ⊢[PRAAx] matIntegral p B N N) :
    Γ ⊢[PRAAx] matIntegral p (matScale c (matScale c (rightMap A B N N N) N N) N N) N N :=
  matDivisible_of_same (flip (chain (rightMap_scale_left _ _ _ _ _ _)
    (matScale_congr (.eqRefl c) (rightMap_scale_left _ _ _ _ _ _)))) (matIntegral_rightMap hp a b)

theorem clear_defect (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let N := width s e
    let c := naturalPoint p
    let T := rightMap (towerChart s e p k) (defect s e p k) N N N
    Γ ⊢[PRAAx] matIntegral p (matScale c (matScale c T N N) N N) N N := by
  let N := width s e
  let c := naturalPoint p
  let X := omegaMat (halfRank s e)
  let B := outbound s e p k
  let C := inbound s e p k
  have u := clear_transition s e hp hk
  have t := integral_frame s e p hk
  have x := matIntegral_of_integerCells hp (omegaMat_integer (halfRank s e))
  have b := matDivisible_of_same (flip (rightMap_scale_right c X B N N N))
    (matIntegral_rightMap hp x u.andE₁)
  have v := matDivisible_of_same (flip (chain (rightMap_scale_left c C _ N N N)
    (matScale_congr (.eqRefl c) (rightMap_scale_right c C _ N N N))))
    (matIntegral_rightMap hp u.andE₂ b)
  have f := matIntegral_of_integerCells hp t.andE₂.andE₁
  have y := scaled_left hp v f
  have w := raise_scale hp (raise_scale hp (matIntegral_rightMap hp f x))
  have d := matDivisible_of_same (chain (matScale_congr (.eqRefl c) (matScale_sub c _ _ N N))
    (matScale_sub c _ _ N N)) (matDivisible_matSub hp y w)
  exact matDivisible_of_same (flip (chain (rightMap_scale_right _ _ _ _ _ _)
    (matScale_congr (.eqRefl c) (rightMap_scale_right _ _ _ _ _ _))))
    (matIntegral_rightMap hp (matIntegral_of_integerCells hp t.andE₁) d)

#print axioms clear_defect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
