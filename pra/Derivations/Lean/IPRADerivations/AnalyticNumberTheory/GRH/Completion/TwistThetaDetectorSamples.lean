import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorFubini
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMarkedEnvelope

/-! The detector sample matrix uses the literal original theta observations
at the left endpoints of the uniform quadrature. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorSamples

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalConvexSecants (scale)
open RationalFiniteFubini (column)
open TwistThetaDetectorFubini (markedEntries weightedEntries marked_entry_at
  weighted_first_moment_at column_first_moment)
open TwistThetaMarkedEnvelope (lowerBody sampleData subst_sampleData)
open TwistThetaMarkedFirstMoment (firstMoment first_moment_congr)
open TwistThetaOriginalCoefficients (originalBody originalData subst_originalData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The chart used by both the harmonic weights and the original samples. -/
def gridData (N K T j p x z H : PTm n) : PTm n :=
  pairT (pairT K (pairT T N)) (pairT (pairT j p) (pairT (pairT x z) H))

ipra_subst gridData

private def nodeSample (f : PTm 2) (i t N K T j p x z H : PTm n) : PTm n :=
  let U := K+t
  let V := T*K
  inst2 (lowerBody (originalBody f)) i (sampleData N U V (originalData U V j p x z) H)

ipra_subst nodeSample [subst_inst2, subst_sampleData, subst_originalData]

/-- The candidate-by-panel matrix of the actual lower square-root samples. -/
def samplePanels (f : PTm 2) : PTm 3 :=
  let g := fstT (var 2)
  let s := sndT (var 2)
  let chart := sndT g
  let clocks := fstT s
  let data := sndT s
  let inputs := fstT data
  nodeSample f (var 0) (var 1) (sndT chart) (fstT g) (fstT chart) (fstT clocks) (sndT clocks)
    (fstT inputs) (sndT inputs) (sndT data)

def harmonicWeight : PTm 2 := fraction one (fstT (fstT (var 1))+var 0)

theorem harmonic_weight_at (t N K T j p x z H : PTm n) :
    Γ ⊢[PRAAx] inst2 harmonicWeight t (gridData N K T j p x z H) ≐ fraction one (K+t) := by
  simp only [harmonicWeight, inst2, subst_fraction, subst_fstT, PTm.subst_add, PTm.subst_succ,
    PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, gridData]
  have Kread := (congrFst (fst_pair (Γ := Γ) (pairT K (pairT T N))
    (pairT (pairT j p) (pairT (pairT x z) H)))).eqTrans (fst_pair K (pairT T N))
  ipra_congr (fraction one (var 0) : PTm 1) with [congrAdd Kread (.eqRefl t)] using [subst_fraction]

theorem sample_panel_at (f : PTm 2) (i t N K T j p x z H : PTm n) :
    let U := K+t
    let V := T*K
    Γ ⊢[PRAAx] inst3 (samplePanels f) i t (gridData N K T j p x z H) ≐
      inst2 (lowerBody (originalBody f)) i (sampleData N U V (originalData U V j p x z) H) := by
  intro U V
  simp only [samplePanels, inst3, subst_nodeSample, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, gridData]
  let g := pairT K (pairT T N)
  let s := pairT (pairT j p) (pairT (pairT x z) H)
  have grid := fst_pair (Γ := Γ) g s
  have rest := snd_pair (Γ := Γ) g s
  have chart := (congrSnd grid).eqTrans (snd_pair K (pairT T N))
  have clocks := (congrFst rest).eqTrans (fst_pair (pairT j p) (pairT (pairT x z) H))
  have values := (congrSnd rest).eqTrans (snd_pair (pairT j p) (pairT (pairT x z) H))
  have inputs := (congrFst values).eqTrans (fst_pair (pairT x z) H)
  change Γ ⊢[PRAAx] _ ≐ nodeSample f i t N K T j p x z H
  ipra_congr (nodeSample f (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
    with [.eqRefl i, .eqRefl t, (congrSnd chart).eqTrans (snd_pair T N),
      (congrFst grid).eqTrans (fst_pair K (pairT T N)), (congrFst chart).eqTrans (fst_pair T N),
      (congrFst clocks).eqTrans (fst_pair j p), (congrSnd clocks).eqTrans (snd_pair j p),
      (congrFst inputs).eqTrans (fst_pair x z), (congrSnd inputs).eqTrans (snd_pair x z),
      (congrSnd values).eqTrans (snd_pair (pairT x z) H)]
    using [subst_nodeSample, g, s]

/-- The unweighted column is the original sampled first moment at this grid node. -/
theorem sampled_first_moment (detector f : PTm 2) (X t y N K T j p x z H : PTm n) :
    let U := K+t
    let V := T*K
    let d := gridData N K T j p x z H
    let obs := sampleData N U V (originalData U V j p x z) H
    Γ ⊢[PRAAx] column (markedEntries detector (samplePanels f)) t X (pairT y d) ≐
      firstMoment detector (lowerBody (originalBody f)) X y obs := by
  intro U V d obs
  let a := samplePanels f
  apply first_moment_congr
  ipra_enter [_hi] using [d, obs, U, V, subst_gridData, subst_sampleData, subst_originalData, subst_pairT]
  let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let d' := gridData (Syn.shift N) (Syn.shift K) (Syn.shift T) (Syn.shift j) (Syn.shift p)
    (Syn.shift x) (Syn.shift z) (Syn.shift H)
  have read := (GaussianRationalFubini.column_entry (Γ := Δ) (markedEntries detector a)
    i (Syn.shift t) (pairT (Syn.shift y) d')).eqTrans
      (marked_entry_at detector a i (Syn.shift t) (Syn.shift y) d')
  have sample := sample_panel_at (Γ := Δ) f i (Syn.shift t) (Syn.shift N) (Syn.shift K) (Syn.shift T)
    (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z) (Syn.shift H)
  simpa only [GaussianRationalFubini.column_body_at, scale, Syn.shift, Δ, a, d', i] using
    read.eqTrans (multiply_congr (.eqRefl _) sample)

/-- The column of the actual quadrature matrix reads the original sampled
first moment with exactly the harmonic weight of that panel. -/
theorem weighted_sample_column (detector f : PTm 2) (X t y N K T j p x z H : PTm n) :
    let U := K+t
    let V := T*K
    let d := gridData N K T j p x z H
    let obs := sampleData N U V (originalData U V j p x z) H
    Γ ⊢[PRAAx] column (markedEntries detector (weightedEntries (samplePanels f) harmonicWeight)) t X
      (pairT y d) ≐ multiply (fraction one U) (firstMoment detector (lowerBody (originalBody f)) X y obs) := by
  intro U V d obs
  let a := samplePanels f
  have fixedWeight := harmonic_weight_at (Γ := Γ) t N K T j p x z H
  have sameFirst := (column_first_moment (Γ := Γ) detector a t X y d).eqSymm.eqTrans
    (sampled_first_moment detector f X t y N K T j p x z H)
  exact (weighted_first_moment_at detector harmonicWeight a t X y d).eqTrans (multiply_congr fixedWeight sameFirst)

#print axioms sample_panel_at
#print axioms sampled_first_moment
#print axioms weighted_sample_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorSamples
