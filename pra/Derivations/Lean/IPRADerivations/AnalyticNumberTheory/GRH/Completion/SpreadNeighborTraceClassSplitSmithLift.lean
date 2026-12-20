import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithModel

/-! At every scheduled prime and every admissible rank, the
integral chart gives a split neighbor and a p-integral isometry
modulo each power of p. The initial inverse is globally integral. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (canonicalCells_of_integerCells)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (subst_adjoint)
open SpreadMatrixTrace (same subst_same)
open GaussianRationalHorner (subst_qmul subst_qadd subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalFiberVandermonde (subst_table subst_delta)
open SpreadCodedCyclotomicGramInverse (subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

variable {a b x y r : PTm n} {L R H K T : PTm n}
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborSplitWeak (model subst_supported)
open SpreadCodedPAdicIntegrality
open SpreadNeighborSplitWeak (width modulus gram neighbor hensel_of_model)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells henselLiftOfApprox towerLatticeInv)

theorem chart_support (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    Γ ⊢[PRAAx] model p one k (gram s e (towerChart s e p k)) (width s e) := by
  have v := valid_tower (Γ := Γ) s e
  unfold valid compatible at v
  ipra_rcases v as ⟨l,r,_,_,_,_,d⟩
  have b := tower_data s e hp
  let X := shear p (modulus s e)
  let W := invRoot p (modulus s e)
  have h := unimodular_columns hp (tower_room s e hp a).andE₁ a
  exact model_of_bases hp hk b.andE₁ b.andE₂.andE₂ (residual_pair s e).andE₂.andE₁ l r d
    (qDivisible_congr _ _ (binary_norm lo (four00 X (X*W+one) one W)
      (four10 X (X*W+one) one W)).eqSymm (value_zero hp (cube_pos hp) (cube_power p) h.andE₁))
    (qDivisible_congr _ _ (binary_norm hi (four01 X (X*W+one) one W)
      (four11 X (X*W+one) one W)).eqSymm (value_zero hp (cube_pos hp) (cube_power p) h.andE₂))

theorem integral_lift (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let U := towerChart s e p k
    let F := towerBack s e p k
    let N := width s e
    let G' := neighbor s e U p k
    let K := towerLattice s e
    let Fr := henselLiftOfApprox p (num 9239 * modulus s e) one (towerLatticeInv s e) G' K F N r
    Γ ⊢[PRAAx] integerCells U N ⋏ integerCells F N ⋏ same (rightMap U F N N N) (matId N) N N ⋏
      matIntegral p G' N N ⋏ matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      matIntegral p Fr N N ⋏ matDivisible p one (matSub Fr F N N) N N := by
  have v := integral_frame s e p hk
  ipra_rcases v as ⟨u,f,g,_⟩
  exact .andI u (.andI f (.andI g
    (hensel_of_model s e _ p k one _ r hp (le_refl one) (tower_room s e hp a).andE₂
      (matIntegral_of_integerCells hp u) (canonicalCells_of_integerCells f) (matIntegral_of_integerCells hp f)
      g (chart_support s e hp hk a))))

#print axioms chart_support
#print axioms integral_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
