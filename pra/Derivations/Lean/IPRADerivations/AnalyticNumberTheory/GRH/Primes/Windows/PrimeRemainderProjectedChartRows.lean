import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaNormalizedPhysicalRows
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalReconstruction

/-! Feed a comparison on the real axis into the unchanged literal
normalized-moment chart. The projected coefficient buffer retains
the bound on the factorial-scaled leading coefficient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderProjectedChartRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianGammaRealValues (projection projection_distance projection_represents)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical_unique evaluate qmul qmul_canonical qzero represents_congr)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (natScale natScale_canonical natScale_congr natScale_represents)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSyntheticDivision (qzero_canonical)
open PrimeRemainderRealPolynomial (coefficients coefficient_at evaluate_at_real_vertex)
open RationalGaussianEmbedding (axis axis_zero canonical_axis_roundtrip embed_canonical native)
open SignedGammaGeometricRowPayment (modelValue nodeCount subst_modelValue subst_nodeCount)
open SignedGammaNormalizedPhysicalRows (normalizedChartRows)
open SignedGammaWindowSelection (Grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each normalized literal model is real, and its projected distance
is measured against the original complex polynomial at the same node. -/
def projectedChartRows (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2)
    (p y scale C Q E D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (nodeCount grid p)) ⟶
    let value := qmul (Syn.shift scale)
      (modelValue grid H fpos fneg (fstT (Syn.shift p)) (inst2 f (var 0) (Syn.shift y)))
    axis value ⋏ distanceBounded (projection value)
      (projection (evaluate (Syn.shift C) (radiusPoint (var 0) (Syn.shift Q))))
      (Syn.shift E) (Syn.shift D))

private theorem shift_nodeCount (grid : Grid) (p : PTm n) :
    Syn.shift (nodeCount grid p) = nodeCount grid (Syn.shift p) :=
  subst_nodeCount (fun i => var i.succ) grid p

ipra_subst projectedChartRows [Syn.subst_shift,Syn.shift_subst,shift_nodeCount,subst_modelValue]

private theorem projected_chart_at (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2)
    (p y scale C Q E D j : PTm n)
    (rows : Γ ⊢[PRAAx] projectedChartRows grid H fpos fneg f p y scale C Q E D)
    (hj : Γ ⊢[PRAAx] lt j (nodeCount grid p)) :
    let value := qmul scale (modelValue grid H fpos fneg (fstT p) (inst2 f j y))
    Γ ⊢[PRAAx] axis value ⋏ distanceBounded (projection value)
      (projection (evaluate C (radiusPoint j Q))) E D := by
  intro value
  ipra_elim rows at j with [hj] using [projectedChartRows, value]

theorem normalized_chart_rows_of_projection (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2)
    (p y scale C Q E D : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (rows : Γ ⊢[PRAAx] projectedChartRows grid H fpos fneg f p y scale C Q E D) :
    Γ ⊢[PRAAx] normalizedChartRows grid H fpos fneg f p y scale (coefficients C) Q E D := by
  ipra_enter [hj] with [hQ,rows] using [normalizedChartRows]
  let j : PTm (n+1) := var 0
  let p' := Syn.shift p
  let y' := Syn.shift y
  let C' := Syn.shift C
  let Q' := Syn.shift Q
  let value := qmul (Syn.shift scale) (modelValue grid H fpos fneg (fstT p') (inst2 f j y'))
  have atRow := projected_chart_at grid H fpos fneg f p' y' (Syn.shift scale) C' Q'
    (Syn.shift E) (Syn.shift D) j rows hj
  exact distance_congr (canonical_axis_roundtrip value (qmul_canonical _ _) atRow.andE₁)
    (evaluate_at_real_vertex C' j Q' hQ) (.eqRefl _) (.eqRefl _) atRow.andE₂

private theorem projection_natScale (t q : PTm n) :
    Γ ⊢[PRAAx] projection (natScale t q) ≐ natScale t (projection q) := by
  let a := rawGaussian q
  let D := rawDen q
  let w := ComplexLogarithmRemainder.scale t a
  let r := native (ComplexLogarithmRemainder.re a)
  have hD := raw_den_positive (Γ := Γ) q
  have raw := raw_represents (Γ := Γ) q
  have lhs := projection_represents _ w D (natScale_represents t q a D hD raw)
  have rhs := natScale_represents t (projection q) r D hD (projection_represents q a D raw)
  have realScale : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.scale t r)
      (native (ComplexLogarithmRemainder.re w)) := by
    apply GaussianRootAlgebra.equal_of_values
    all_goals
      simp only [w,r,native,ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,
        GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,ZT.toZ_ofNat]
      try ipra_simps
      try ring
  exact canonical_unique _ _ _ D (embed_canonical _) (natScale_canonical _ _) hD lhs
    (represents_congr (.eqRefl _) realScale (.eqRefl _) rhs)

/-- Projecting the leading coefficient leaves its scaled norm bound
valid at the same denominator and with the same numerator. -/
theorem projected_leading_bound (C t A B : PTm n) (hC : Γ ⊢[PRAAx] le one (length C))
    (hB : Γ ⊢[PRAAx] le one B) (bound : Γ ⊢[PRAAx] bounded (natScale t (entry C zero)) A B) :
    Γ ⊢[PRAAx] bounded (natScale t (entry (coefficients C) zero)) A B := by
  let v := natScale t (entry C zero)
  have near : Γ ⊢[PRAAx] distanceBounded v qzero A B :=
    bound_congr (qsub_zero_right v (natScale_canonical _ _)).eqSymm (.eqRefl _) (.eqRefl _) bound
  have proj := projection_distance v qzero A B hB near
  have target : Γ ⊢[PRAAx] projection v ≐ natScale t (entry (coefficients C) zero) :=
    (projection_natScale t (entry C zero)).eqTrans
      (natScale_congr (.eqRefl _) (coefficient_at C zero hC).eqSymm)
  have nearValue := distance_congr target (canonical_axis_roundtrip qzero qzero_canonical axis_zero)
    (.eqRefl _) (.eqRefl _) proj
  exact bound_congr (qsub_zero_right _ (natScale_canonical _ _)) (.eqRefl _) (.eqRefl _) nearValue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderProjectedChartRows
