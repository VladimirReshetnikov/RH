import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimSupport

/-! An ordinary column of the second packet is integral even if the
two packets now use the same residual basis. -/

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





open GaussianRationalSyntheticDivision (qmul_zero_left)
open SpreadCodedTraceFamily (rightMap_kron kron_same_of_same)
open Denominator (ready first_row)
open SpreadNeighborSplitWeak (modulus)

def bothInput (s e q : PTm n) :=
  let W := halfRank s e
  kron (frameX s e q) (basis s e) two two W W

ipra_subst basis [subst_L]
ipra_subst bothInput [subst_kron,subst_frameX,subst_basis,subst_halfRank]

theorem front_row (L K : PTm n) (g : Γ ⊢[PRAAx] same (rightMap Y X two two two) (matId two) two two)
    (hk : Γ ⊢[PRAAx] le k u) (hi : Γ ⊢[PRAAx] lt i k)
    (hj : Γ ⊢[PRAAx] lt j u) :
    let N := two*u
    Γ ⊢[PRAAx] cell (rightMap (unchart Y H K u k) (kron X L two two u u) N N N) i (u*one+j) ≐ qzero := by
  have z : Γ ⊢[PRAAx] lt zero two := lo
  have b : Γ ⊢[PRAAx] lt one two := SpreadNeighborSplitChart.hi
  have v := lt_of_lt_of_le hi hk
  have r := first_row (kron Y H two two u u) (kron Y K two two u u) hk v
  ipra_rw [(place_left u hi).andE₁] at r using [subst_matchesRow]
  have c : Γ ⊢[PRAAx] matchesCol (kron X L two two u u) (kron X L two two u u)
      (u*one+j) (u*one+j) (two*u) := .allI (.impI (.eqRefl _))
  have a : Γ ⊢[PRAAx] lt i (two*u) := by ipra_le! with [v]
  have w := flat_lt b hj
  have f := select_product a w (flat_lt z v) w r c
  have t := tensor_product (kron_isKron (Γ := Γ) Y H two two u u) (kron_isKron X L two two u u)
  have o := (read g z b).eqTrans ((matId_at _ _ _ z b).eqTrans
    (delta_unequal zero one (.impI (lt_irrefl one _ (lt_congr Prf.hyp0 (.eqRefl _) (le_refl one))))))
  exact f.eqTrans ((isKron_read t z v b hj).eqTrans
    ((qmul_congr o (.eqRefl _)).eqTrans (qmul_zero_left _)))

theorem front_tail (L H K : PTm n) (g : Γ ⊢[PRAAx] same (rightMap Y X two two two) (matId two) two two)
    (hk : Γ ⊢[PRAAx] le k u) (hj : Γ ⊢[PRAAx] lt j u) :
    let N := two*u
    Γ ⊢[PRAAx] tail (rightMap (unchart Y H K u k) (kron X L two two u u) N N N) k (u*one+j) := by
  dsimp only
  unfold tail
  ipra_enter [hi] with [g,hk,hj] using [subst_unchart,subst_kron,subst_same,subst_rightMap,
    subst_matId,subst_cell,subst_qzero]
  exact front_row _ _ g hk hi hj

theorem both_integer (s e q : PTm n) :
    Γ ⊢[PRAAx] integerCells (bothInput s e q) (width s e) :=
  integerCells_of_isKron (kron_isKron _ _ _ _ _ _) (four_integer _ _ _ _) (basis_light s e).andE₁

#print axioms front_row
#print axioms front_tail
#print axioms both_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
