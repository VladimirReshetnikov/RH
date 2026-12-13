import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimColumn

/-! A prime-power factor costs at most two, and the dyadic factor
costs exactly one. -/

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





open SpreadCodedCyclotomicGramInverse (iterWidth iterWidth_zero iterWidth_succ)
open SpreadNeighborOrdinaryConductor (bases bases_0 bases_ge_two)

theorem light_change (w : Γ ⊢[PRAAx] N ≐ u) (e : Γ ⊢[PRAAx] r ≐ d)
    (a : Γ ⊢[PRAAx] light A u d) : Γ ⊢[PRAAx] light A N r := by
  ipra_rw [w,e] using [subst_light]
  exact a

theorem power_light (e : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] light (powerBases p e).L (pw p e * pred p) two := by
  have t : Γ ⊢[PRAAx] lt zero (pred p) := by
    have h := Common.pos_of_one_le (le_trans Common.one_le_two hp)
    ipra_le! with [h,hp]
  exact light_change (.eqRefl _) (one_mul _).eqSymm (light_kron (id_light _) (left_light t))

theorem dyadic_light (e : PTm n) (hp : Γ ⊢[PRAAx] p ≐ two) :
    Γ ⊢[PRAAx] light (powerBases p e).L (pw p e * pred p) one := by
  have v : Γ ⊢[PRAAx] pred p ≐ one := by
    ipra_rw [hp]
    exact pred_succ _
  have g : Γ ⊢[PRAAx] light (left (pred p) zero) (pred p) one := by
    ipra_rw [v] using [subst_light,subst_left]
    exact two_light
  exact light_change (.eqRefl _) (one_mul _).eqSymm (light_kron (id_light _) g)

theorem factor_light (E : PTm 2) (x : PTm n) (l : ℕ) :
    Γ ⊢[PRAAx] light (factorBases E x (l+1)).L (iterWidth bases E (num (l+1)) x)
      (pw two (num l)) := by
  induction l with
  | zero =>
    have t := light_change (iterWidth_zero (Γ := Γ) bases E x) (.eqRefl one) (id_light one)
    exact light_change (iterWidth_succ bases E (num 0) x)
      ((pw_zero two).eqTrans (one_mul _).eqSymm) (light_kron t (dyadic_light _ (bases_0 x)))
  | succ l ih =>
    exact light_change (iterWidth_succ bases E (num (l+1)) x) (pw_succ two (num l))
      (light_kron ih (power_light _ (bases_ge_two _ _)))

#print axioms light_change
#print axioms power_light
#print axioms dyadic_light
#print axioms factor_light

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
