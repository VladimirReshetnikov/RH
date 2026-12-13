import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimTail

/-! The unscaled first-basis directions beyond the selected rank
have no components in the enlarged part of the inverse chart. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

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
variable {C P F G W E Z M t m d r : PTm n}
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_mul zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr signed_zero signed_one subst_signed)
open SpreadNeighborDeterminantDivisor (signed_balance)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Ternary (numOf subst_numOf)
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)





open GaussianRationalSyntheticDivision (qmul_zero_right)
open Denominator (ready first_product)

theorem missing (h : Γ ⊢[PRAAx] same (rightMap H L u u u) (matId u) u u)
    (hi : Γ ⊢[PRAAx] lt i k) (hk : Γ ⊢[PRAAx] le k j) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] cell (rightMap H L u u u) i j ≐ qzero := by
  have t := lt_of_lt_of_le hi hk
  have d : Γ ⊢[PRAAx] neg (i ≐ j) := .impI (lt_irrefl j _ (lt_congr Prf.hyp0 (.eqRefl _) t.wk))
  have r := lt_of_lt_of_le t (le_of_lt hj)
  exact (read h r hj).eqTrans ((matId_at _ _ _ r hj).eqTrans (delta_unequal _ _ d))

theorem missing_at (K : PTm n) (c : Γ ⊢[PRAAx] canonicalCells X two two)
    (h : Γ ⊢[PRAAx] same (rightMap H L u u u) (matId u) u u)
    (hi : Γ ⊢[PRAAx] lt i k) (hk : Γ ⊢[PRAAx] le k j) (hj : Γ ⊢[PRAAx] lt j u) :
    let m := two*u
    Γ ⊢[PRAAx] cell (rightMap (unchart X H K u k) (doubled L u) m m m) i j ≐ qzero := by
  have hu := le_trans hk (le_of_lt hj)
  have y := first_product L X H K c hu lo (lt_of_lt_of_le hi hu) hj
  have g := (place_left u hi).andE₁
  have z : Γ ⊢[PRAAx] u*zero+j ≐ j := by ipra_ring
  ipra_rw [g,z] at y using [subst_cell]
  exact y.eqTrans ((qmul_congr (.eqRefl _) (missing h hi hk hj)).eqTrans (qmul_zero_right _))

theorem frame_tail (K : PTm n) (c : Γ ⊢[PRAAx] canonicalCells X two two)
    (h : Γ ⊢[PRAAx] same (rightMap H L u u u) (matId u) u u)
    (hk : Γ ⊢[PRAAx] le k j) (hj : Γ ⊢[PRAAx] lt j u) :
    let m := two*u
    Γ ⊢[PRAAx] tail (rightMap (unchart X H K u k) (doubled L u) m m m) k j := by
  dsimp only
  unfold tail
  ipra_enter [hi] with [c,h,hk,hj] using [subst_unchart,subst_doubled,subst_canonicalCells,
    subst_same,subst_rightMap,subst_matId,subst_cell,subst_qzero]
  exact missing_at _ c h hi hk hj

theorem frame_pair (x : Γ ⊢[PRAAx] canonicalCells X N N)
    (g : Γ ⊢[PRAAx] same (rightMap J H N N N) (matId N) N N)
    (a : Γ ⊢[PRAAx] ready X J N k)
    (b : Γ ⊢[PRAAx] integerCells H N) (d : Γ ⊢[PRAAx] integerCells D N)
    (t : Γ ⊢[PRAAx] tail (rightMap H D N N N) k j)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] isIntCell (cell (rightMap X D N N N) i j) := by
  have v := chain (assoc X J H N N N N) (chain (pre X N g) (rightMap_id_right _ _ _ x))
  have r := chain (flip (assoc (rightMap X J N N N) H D N N N N)) (post D N v)
  exact isIntCell_congr (read r hi hj) (tail_pair a (integerCells_rightMap b d) t hi hj)

#print axioms missing
#print axioms missing_at
#print axioms frame_tail
#print axioms frame_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
