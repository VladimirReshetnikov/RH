import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeExact

/-! An integral inverse forces the signed determinant to be a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborSplitWeak (liftTable lift_at natural_chart subst_liftTable)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadNeighborOrdinaryBlock (block block00 block01 block10 block11 lt_two_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedKroneckerDeterminant
open SpreadCodedTowerHenselSeed (rightMap_same_matrixProduct)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
variable {A B C D X Y m u : PTm n}

open SourceCoefficientReductionSignedScalar (signed signed_congr signed_one signed_neg)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qone)
open SpreadNeighborDeterminantDivisor (signed_balance)

private theorem left_unit (h : Γ ⊢[PRAAx] x*y ≐ one) :
    Γ ⊢[PRAAx] x ≐ one := by
  have pos {z w : PTm n} (e : Γ ⊢[PRAAx] z*w ≐ one) : Γ ⊢[PRAAx] le one z := by
    refine .orE (zero_or_succ z) ?_ (le_congr (.eqRefl _) Prf.hyp0.eqSymm (Common.one_le_succ _))
    have f := e.wk.eqSymm.eqTrans ((congrMul Prf.hyp0 (.eqRefl w)).eqTrans (zero_mul w))
    exact .botE _ (lt_irrefl zero _ (lt_congr (.eqRefl zero) f (le_refl one)))
  have hy := pos ((mul_comm y x).eqTrans h)
  exact le_antisymm (le_congr (Common.mul_one_right _) h (mul_le_mul_left x hy)) (pos h)

private theorem signed_pos {a b c d : PTm n}
    (h : Γ ⊢[PRAAx] (a*c+b*d)+zero ≐ one+(a*d+b*c)) (t : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] signed a b ≐ qone := by
  have x := eq_add_of_le t
  have s : Γ ⊢[PRAAx] le d c := by
    refine .orE (le_total d c) Prf.hyp0 ?_
    have y := eq_add_of_le (Prf.hyp0 : le c d :: Γ ⊢[PRAAx] le c d)
    have e : le c d :: Γ ⊢[PRAAx] one + monus a b * monus d c ≐ zero := by
      ipra_lc -natEq h.wk + (𝔞 c - 𝔞 d) * natEq x.wk - 𝔞 (monus a b) * natEq y
    exact .botE _ (lt_zero_absurd _ (le_congr (.eqRefl one) e (le_of_eq_add (d := monus a b * monus d c) (.eqRefl _))))
  have y := eq_add_of_le s
  have e : Γ ⊢[PRAAx] monus a b * monus c d ≐ one := by
    ipra_lc natEq h - (𝔞 c - 𝔞 d) * natEq x - 𝔞 (monus a b) * natEq y
  refine (signed_congr ?_).eqTrans signed_one
  ipra_lc natEq x + natEq (left_unit e)

theorem signed_unit {a b c d : PTm n}
    (h : Γ ⊢[PRAAx] qmul (signed a b) (signed c d) ≐ qone) :
    Γ ⊢[PRAAx] (signed a b ≐ qone) ⋎ (signed a b ≐ qnegative qone) := by
  have e := signed_balance ((SourceCoefficientReductionSignedScalar.signed_mul a b c d).eqSymm.eqTrans
    (h.eqTrans signed_one.eqSymm))
  refine .orE (le_total b a) (.orI₁ (signed_pos e.wk Prf.hyp0)) (.orI₂ ?_)
  have r : Γ ⊢[PRAAx] b*d+a*c+zero ≐ one+(b*c+a*d) := by ipra_lc natEq e
  refine (signed_neg b a).eqSymm.eqTrans ?_
  ipra_congr (qnegative (var 0) : PTm 1) with [signed_pos r.wk Prf.hyp0]
    using [GaussianRationalMetric.subst_qnegative]

#print axioms signed_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
