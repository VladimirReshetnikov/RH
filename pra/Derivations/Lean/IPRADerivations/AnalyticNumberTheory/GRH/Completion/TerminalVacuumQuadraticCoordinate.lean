import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicOriginalCoordinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumZetaCoordinateLinear

/-! The relative cyclotomic trace for coefficients in a quadratic
basis is the specialization of the two rational multiplication
traces. This also gives a direct sampled coordinate with a paid error. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticCoordinate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit)
open GaussianPolynomialMonicCompanion (rowShape values_length)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open TerminalVacuumCyclotomicCofactorCap (coefficientCap subst_coefficientCap)
open TerminalVacuumCyclotomicEmbeddingTrace (coefficients subst_coefficients degree)
open TerminalVacuumCyclotomicEvaluation (coeffBody)
open TerminalVacuumCyclotomicOriginalCoordinate (matrixCoordinate originalCoordinate coordinate_eq)
open TerminalVacuumCyclotomicOrbitTrace (source_length)
open TerminalVacuumZetaCoordinate (coordinate observedCoordinateAtUnit)
open TerminalVacuumZetaCoordinateLinear (combine combine_at coordinate_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coeffDatum (G P : PTm n) := pairT (coefficients G P) (degree P)
def data (G H P w : PTm n) := TerminalVacuumZetaCoordinateLinear.data w (coeffDatum G P) (coeffDatum H P)
def body : PTm 2 := combine coeffBody coeffBody
def matrixValue (G H P k w : PTm n) := qadd (matrixCoordinate G P k) (qmul w (matrixCoordinate H P k))
def value (G H P k w : PTm n) := coordinate body P k (phi P) (data G H P w)
def sample (G H P k w a t : PTm n) := observedCoordinateAtUnit body P a k (phi P) (data G H P w) t
def cap (G H P B : PTm n) := coefficientCap (coefficients G P)+B*coefficientCap (coefficients H P)

ipra_subst coeffDatum [subst_coefficients,degree,phi,subst_ap2]
ipra_subst data [TerminalVacuumZetaCoordinateLinear.subst_data,subst_coeffDatum]
ipra_subst cap [subst_coefficientCap,subst_coefficients]

/-- The coordinate with specialized quadratic coefficients is exactly
the specialization of the two actual rational matrix coordinates. -/
theorem specialized_eq (b G H k w : PTm n) (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (hH : Γ ⊢[PRAAx] rowShape H (phi (succ b)) zero) (hk : Γ ⊢[PRAAx] le k (succ b)) :
    Γ ⊢[PRAAx] value G H (succ b) k w ≐ matrixValue G H (succ b) k w :=
  (coordinate_linear coeffBody coeffBody (succ b) k (phi (succ b)) w (coeffDatum G (succ b)) (coeffDatum H (succ b))).eqTrans
    (qadd_congr (coordinate_eq b G k hG hk).eqSymm (qmul_congr (.eqRefl w) (coordinate_eq b H k hH hk).eqSymm))

private theorem coefficient_caps (G P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] summandsBounded coeffBody (phi P) (coeffDatum G P) (coefficientCap (coefficients G P)) one := by
  let C := coefficients G P
  let N := degree P
  let A := coefficientCap C
  have len := source_length G P hP
  have same : Γ ⊢[PRAAx] succ N ≐ phi P := len.eqSymm.eqTrans (values_length _ _ _)
  have cap : Γ ⊢[PRAAx] summandsBounded coeffBody (succ N) (coeffDatum G P) A one :=
    TerminalVacuumCyclotomicComputedProduct.coefficient_rows C N A len (le_refl _)
  change Γ ⊢[PRAAx] summandsBounded coeffBody (phi P) (coeffDatum G P) A one
  ipra_eqSubst (summandsBounded coeffBody (var 0) (Syn.shift (coeffDatum G P)) (Syn.shift A) one : Fm PTm (n+1))
    using same,cap

theorem mixed_caps (G H P w B : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hw : Γ ⊢[PRAAx] bounded w B one) :
    Γ ⊢[PRAAx] summandsBounded body (phi P) (data G H P w) (cap G H P B) one := by
  have cg := coefficient_caps G P hP
  have ch := coefficient_caps H P hP
  unfold summandsBounded
  ipra_enter [hi] with [hw,cg,ch] using [subst_data,subst_cap,subst_bounded,subst_coeffDatum,
    subst_summandsBounded,subst_coefficientCap,subst_coefficients,phi,subst_ap2,one]
  ipra_scope i sh Δ
  let P' := sh P
  let G' := sh G
  let H' := sh H
  let w' := sh w
  let B' := sh B
  let A₀ := coefficientCap (coefficients G' P')
  let A₁ := coefficientCap (coefficients H' P')
  have first := summand_bound_at coeffBody (phi P') (coeffDatum G' P') A₀ one i cg hi
  have second := summand_bound_at coeffBody (phi P') (coeffDatum H' P') A₁ one i ch hi
  have weighted := bounded_product_one_left (le_refl one) hw second
  exact bound_congr (combine_at coeffBody coeffBody w' (coeffDatum G' P') (coeffDatum H' P') i).eqSymm
    (.eqRefl _) (.eqRefl _) (bounded_sum_same _ _ _ _ _ (le_refl one) first weighted)

/-- The literal mixed phase sample approaches the actual quadratic
matrix coordinate at every primitive cyclotomic generator phase. -/
theorem sampled_at_unit (b G H k w B a t : PTm n) (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (hH : Γ ⊢[PRAAx] rowShape H (phi (succ b)) zero) (hk : Γ ⊢[PRAAx] le k (succ b))
    (cop : Γ ⊢[PRAAx] gcd (succ b) a ≐ one) (hw : Γ ⊢[PRAAx] bounded w B one) :
    let P := succ b
    Γ ⊢[PRAAx] distanceBounded (sample G H P k w a t) (matrixValue G H P k w)
      (phi P*cap G H P B) (P*unit t) := by
  intro P
  have hP := Common.one_le_succ (Γ := Γ) b
  exact distance_congr (.eqRefl _) (specialized_eq b G H k w hG hH hk) (.eqRefl _) (.eqRefl _)
    (TerminalVacuumZetaCoordinate.observed_coordinate_at_unit body P a k (phi P) (data G H P w)
      (cap G H P B) t hP cop (mixed_caps G H P w B hP hw))

#print axioms specialized_eq
#print axioms sampled_at_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticCoordinate
