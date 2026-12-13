import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimPower

/-! Uniform bound for all columns of the tower basis. At scale q the
bound is strictly smaller than q on the imaginary CM block. -/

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





open SpreadCodedCyclotomicGramInverse (iterWidth towerAlpha towerBeta)
open SpreadNeighborOrdinaryConductor (bases exponents)
open SpreadNeighborSplitWeak (tower_width)

def basis (s e : PTm n) := (towerBases s e).L

theorem sixteen : Γ ⊢[PRAAx] pw (two : PTm n) (num 4) ≐ num 16 := by
  ipra_rw [pw_succ two (num 3),pw_succ two two,pw_succ two one,pw_succ two zero,pw_zero two] using [pw,subst_ap2]
  ipra_ring

theorem basis_light (s e : PTm n) :
    Γ ⊢[PRAAx] light (basis s e) (halfRank s e) (num 16) := by
  let E := exponents towerAlpha towerBeta
  have w : Γ ⊢[PRAAx] iterWidth bases E (num 5) (pairT s e) ≐ halfRank s e :=
    Common.mul_cancel_eq (Common.pos_of_one_le Common.one_le_two) (tower_width s e)
  exact light_change w.eqSymm sixteen.eqSymm (factor_light E (pairT s e) 4)

theorem room (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (radiusB q * num 16) q := by
  have b := (div_mod_at (Γ := Γ) (x := pred q) (.eqRefl (num 18))).andE₁
  have e := Common.pos_of_one_le hq
  unfold radiusB
  ipra_le! with [b,e]

theorem transformed_small (s e : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] integerCells A (halfRank s e))
    (b : Γ ⊢[PRAAx] integerCells B (halfRank s e))
    (f : Γ ⊢[PRAAx] similitude s e q A B)
    (hi : Γ ⊢[PRAAx] lt i (halfRank s e)) (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    let W := halfRank s e
    Γ ⊢[PRAAx] lt (magnitude (rightMap B (basis s e) W W W) i j) q := by
  have l := basis_light (Γ := Γ) s e
  have d := pair_weight b l.andE₁ (pair_inside s e hq a b f).andE₂ hi hj
  exact lt_of_le_of_lt (le_trans d (mul_le_mul_left _ (light_at l hj))) (room hq)

#print axioms sixteen
#print axioms basis_light
#print axioms room
#print axioms transformed_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
