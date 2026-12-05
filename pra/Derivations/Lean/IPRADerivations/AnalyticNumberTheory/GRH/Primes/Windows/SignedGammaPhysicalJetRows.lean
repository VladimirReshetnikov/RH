import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaPhysicalModelRows
import IPRADerivations.Core.BinderTactics

/-! Transport original physical scalar comparisons to the signed
forward-difference receiver at encoded order. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaPhysicalJetRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (eval_re_code eval_im_code scale)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_numerator_norm radius_represents)
open GaussianPolynomialForwardDifferenceGrid (point sample_lookup samples)
open GaussianPolynomialForwardDifferenceGridError (row_at rowBound)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (canonical_unique evaluate ofGaussian_canonical qmul qzero represents_congr)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale (natScale_canonical natScale_represents natScale)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (power qone)
open GaussianRationalSyntheticDivision (qzero_add)
open GaussianRootAlgebra (equal_of_values re_scale im_scale)
open SignedGammaGeometricAmplitudeBound (amplitudeCap)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaGeometricRowPayment
  (literalRows modelRows modelValue nodeCount subst_modelValue subst_nodeCount)
open SignedGammaMomentBudget (componentMoment)
open SignedGammaMomentJetComparison (momentError)
open SignedGammaSignedSampleJet (signed_against_single_chart source_bound_from_sum)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The stored equispaced nodes are the exact rational
displacements used by the original local polynomial. -/
theorem zero_grid_point (Q j : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] point qzero (radiusPoint one Q) j ≐ radiusPoint j Q := by
  let h := radiusPoint one Q
  have num : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (scale j (radiusNumerator one)) (radiusNumerator j) := by
    apply equal_of_values
    · rw [re_scale]
      simp only [radiusNumerator,eval_re_code,ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_one,map_one,mul_one]
    · rw [im_scale]
      simp only [radiusNumerator,eval_im_code,ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_zero,map_zero]
      ring
  have hScale := natScale_represents j h (radiusNumerator one) Q hQ (radius_represents one Q hQ)
  have hRep := represents_congr (.eqRefl _) num (.eqRefl _) hScale
  exact (qzero_add _ (natScale_canonical j h)).eqTrans
    (canonical_unique _ _ (radiusNumerator j) Q (natScale_canonical j h) (ofGaussian_canonical _ _ hQ)
      hQ hRep (radius_represents j Q hQ))

/-- Compare the physical scalar model directly with the exact
rational evaluation of the common local polynomial. -/
def chartRows (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2)
    (p y C Q E : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (nodeCount grid p)) ⟶
    distanceBounded (modelValue grid H fpos fneg (fstT (Syn.shift p)) (inst2 f (var 0) (Syn.shift y)))
      (evaluate (Syn.shift C) (radiusPoint (var 0) (Syn.shift Q))) (Syn.shift E)
      (pw (Syn.shift Q) (Syn.shift (nodeCount grid p))))

private theorem shift_nodeCount (grid : Grid) (p : PTm n) :
    Syn.shift (nodeCount grid p) = nodeCount grid (Syn.shift p) :=
  subst_nodeCount (fun i => var i.succ) grid p

ipra_subst chartRows [Syn.subst_shift,Syn.shift_subst,shift_nodeCount,subst_modelValue,pw]

private theorem chart_at (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2)
    (p y C Q E j : PTm n) (rows : Γ ⊢[PRAAx] chartRows grid H fpos fneg f p y C Q E)
    (hj : Γ ⊢[PRAAx] lt j (nodeCount grid p)) :
    Γ ⊢[PRAAx] distanceBounded (modelValue grid H fpos fneg (fstT p) (inst2 f j y))
      (evaluate C (radiusPoint j Q)) E (pw Q (nodeCount grid p)) := by
  ipra_elim rows at j with [hj] using [chartRows]

private theorem model_at (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2) (p y W j : PTm n)
    (model : Γ ⊢[PRAAx] modelRows grid H fpos fneg f p y W)
    (hj : Γ ⊢[PRAAx] lt j (nodeCount grid p)) :
    Γ ⊢[PRAAx] entry W j ≐ modelValue grid H fpos fneg (fstT p) (inst2 f j y) := by
  ipra_elim model at j with [hj] using [modelRows]

/-- Join the original finite signed rows and the physical Taylor
rows on the actual two buffers read by forward differences. -/
theorem literal_rows_against_chart (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2)
    (p y W C Q A E : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (literal : Γ ⊢[PRAAx] rowBound (literalRows grid H fpos fneg p) W (nodeCount grid p) A
      (pw Q (nodeCount grid p)))
    (model : Γ ⊢[PRAAx] modelRows grid H fpos fneg f p y W)
    (chart : Γ ⊢[PRAAx] chartRows grid H fpos fneg f p y C Q E) :
    Γ ⊢[PRAAx] rowBound (literalRows grid H fpos fneg p)
      (samples C (nodeCount grid p) qzero (radiusPoint one Q)) (nodeCount grid p) (A+E)
      (pw Q (nodeCount grid p)) := by
  ipra_enter [hj] with [hQ,literal,model,chart]
  let j : PTm (n+1) := var 0
  let p' := Syn.shift p
  let y' := Syn.shift y
  let W' := Syn.shift W
  let C' := Syn.shift C
  let Q' := Syn.shift Q
  let N := nodeCount grid p'
  let L := literalRows grid H fpos fneg p'
  let D := pw Q' N
  have orig := row_at L W' N (Syn.shift A) D j literal hj
  have mdl := model_at grid H fpos fneg f p' y' W' j model hj
  have cmp := chart_at grid H fpos fneg f p' y' C' Q' (Syn.shift E) j chart hj
  have atChart := (sample_lookup C' N qzero (radiusPoint one Q') j hj).eqTrans
    (GaussianRationalTranslation.evaluate_congr (.eqRefl _) (zero_grid_point Q' j hQ))
  exact distance_triangle_same _ _ _ _ _ _ (pw_one_le hQ N) orig
    (distance_congr mdl.eqSymm atChart.eqSymm (.eqRefl _) (.eqRefl _) cmp)

private theorem fine_step_lower (Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.lower (radiusPoint one Q) Q := by
  have raw : Γ ⊢[PRAAx] lower (radiusPoint one Q) one Q :=
    lower_from_representation _ _ Q one Q hQ hQ (radius_represents one Q hQ)
      (le_congr (by ipra_ring)
        (congrMul (.eqRefl _) (radius_numerator_norm one).eqSymm) (le_refl (Q*Q*(one*one))))
  exact raw

/-- The paid physical comparisons yield the original signed
gamma moment against the top coefficient at every encoded order. -/
theorem signed_moment_against_physical_chart (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2)
    (p y W C Q L A D E F : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hd : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A Q)
    (hsmall : Γ ⊢[PRAAx] le (scalarAt H (fstT p)*A) Q)
    (hL : Γ ⊢[PRAAx] bounded (quotient (qsub (sndT p) qone) (radiusPoint one Q)) L one)
    (hC : Γ ⊢[PRAAx] length C ≐ nodeCount grid p)
    (literal : Γ ⊢[PRAAx] rowBound (literalRows grid H fpos fneg p) W (nodeCount grid p) E
      (pw Q (nodeCount grid p)))
    (model : Γ ⊢[PRAAx] modelRows grid H fpos fneg f p y W)
    (chart : Γ ⊢[PRAAx] chartRows grid H fpos fneg f p y C Q F) :
    let x := fstT p
    let g := geometricGrid grid H
    let N := scalarAt H x
    let K := scalarAt grid.order x
    let Upos := ap2 (sumF fpos) N x
    let Uneg := ap2 (sumF fneg) N x
    let R := power (quotient (qsub (sndT p) qone) (radiusPoint one Q)) K
    Γ ⊢[PRAAx] distanceBounded
      (qmul R (qsub (radiusPoint (componentMoment g fpos N x) one)
        (radiusPoint (componentMoment g fneg N x) one)))
      (natScale (fact K) (entry C zero))
      (momentError N K L (amplitudeCap grid H x Upos) A+
        momentError N K L (amplitudeCap grid H x Uneg) A+pw two K*(E+F)) Q := by
  intro x g N K Upos Uneg R
  exact signed_against_single_chart grid H fpos fneg p C (radiusPoint one Q) Q L Upos Uneg A D (E+F)
    hQ hD hu hd (fine_step_lower Q hQ) hstep hsmall hL
    (source_bound_from_sum fpos N x) (source_bound_from_sum fneg N x) hC
    (literal_rows_against_chart grid H fpos fneg f p y W C Q E F hQ literal model chart)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaPhysicalJetRows
