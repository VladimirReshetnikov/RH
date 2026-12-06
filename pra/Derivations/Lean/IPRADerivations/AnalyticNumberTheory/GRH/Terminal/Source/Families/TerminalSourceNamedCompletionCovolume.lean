import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceSampledCompletionCovolume
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionExponential

/-! # The named product bound for the original completed covolume

Use a common later clock for the two actual exponential observations.
Their mixed Hadamard error tends to zero with that clock, and the
existing real-order envelope removes the remaining slack.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceNamedCompletionCovolume

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianBoundedIntegerExponentialSample (stage_input)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at multiply_fast subst_multiplyData)
open GaussianNameBounds (U)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianNamedRealOrderEnvelope (order_from_envelope envelope)
open GaussianRadiusExponentialName (input name_regular subst_input)
open GaussianRationalHorner (qmul_canonical)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianSignedNameExponentialOrder (realSamples subst_realSamples)
open RationalGaussianEmbedding (embed embed_canonical embed_axis subst_embed)
open RationalIntegerNormalization (normalize)
open RationalValueBounds (upper upper_congr upper_mono)
open TerminalCompletionExponential (completionExponent completion_order_of_exponential_product)
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open TerminalSourceSampledCompletionCovolume (namedCohortCaps subst_namedCohortCaps sampled_completion_covolume
  sampleBudget subst_sampleBudget)
open TerminalSourceShortNorm (stackedRows subst_stackedRows)
open TerminalWeightedGramNamedCovolume (volumeData subst_volumeData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

def mixedVolumeData (f g : PR 2) (k r R y S z : PTm n) : PTm n :=
  multiplyData (expF f) (expF g) (volumeData r R y) (volumeData (monus k r) S z)

ipra_subst mixedVolumeData [subst_multiplyData, subst_volumeData, PTm.subst_monus]

private theorem completion_envelope_at (f g : PR 2) (p F X c b N k r R y S z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le r k)
    (hf : Γ ⊢[PRAAx] input f R y) (hg : Γ ⊢[PRAAx] input g S z)
    (fr : Γ ⊢[PRAAx] realSamples f y) (gr : Γ ⊢[PRAAx] realSamples g z)
    (rows : Γ ⊢[PRAAx] namedCohortCaps f g F X c b N k r R y S z) :
    let d := scalarDet (weightedGram unitWeight (stackedRows F X c b N k) (b*c) k zero) k
    Γ ⊢[PRAAx] upper (fstT (ap2 constantF p d))
      (fstT (ap2 (multiplyF (expF f) (expF g)) p (mixedVolumeData f g k r R y S z)))
      (sampleBudget r (monus k r) R S) (unit p) := by
  intro d
  let m := monus k r
  let V := volumeData r R y
  let W := volumeData m S z
  let t := GaussianFastValueCut.exponent (multiplyModulus (expF f) (expF g) V W) p
  have cmp := sampled_completion_covolume f g t F X c b N k r R y S z hb hc hr hf hg fr gr rows
  have exactProduct := (multiply_at (Γ := Γ) (expF f) (expF g) V W p).eqTrans
    (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _))
  have shifted := upper_congr (congrFst (constant_at p d)).eqSymm (congrFst exactProduct).eqSymm
    (.eqRefl _) (.eqRefl _) cmp
  have later : Γ ⊢[PRAAx] le p t := le_add_right _ _
  have dyadic := GaussianFactorBudget.power_monotone_length two _ _ (le_succ_self one) later
  exact upper_mono _ _ _ _ _ _ (unit_positive t) shifted (mul_le_mul_left _ dyadic)

/-- Original source norms bounded by the two exponential families give
the corresponding named covolume bound on the actual completed rows. -/
theorem named_source_completion_covolume (f g : PR 2) (F X c b N k r R y S z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le r k)
    (hf : Γ ⊢[PRAAx] input f R y) (hg : Γ ⊢[PRAAx] input g S z)
    (fr : Γ ⊢[PRAAx] realSamples f y) (gr : Γ ⊢[PRAAx] realSamples g z)
    (rows : Γ ⊢[PRAAx] namedCohortCaps f g F X c b N k r R y S z) :
    let d := scalarDet (weightedGram unitWeight (stackedRows F X c b N k) (b*c) k zero) k
    Γ ⊢[PRAAx] realOrder constantF (multiplyF (expF f) (expF g)) d (mixedVolumeData f g k r R y S z) := by
  intro d
  let m := monus k r
  let V := volumeData r R y
  let W := volumeData m S z
  have fs := name_regular _ _ _ (stage_input f (succ r) r R y hf (le_succ_self r))
  have gs := name_regular _ _ _ (stage_input g (succ m) m S z hg (le_succ_self m))
  apply order_from_envelope _ _ d (mixedVolumeData f g k r R y S z) (sampleBudget r m R S)
    (constant_regular _) (multiply_fast (expF f) (expF g) V W fs gs)
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let sh (v : PTm n) := Syn.shift v
  let p : PTm (n+1) := var 0
  have hfr : Δ ⊢[PRAAx] input f (sh R) (sh y) := by simpa only [Δ, sh, Fm.shift, Syn.shift, subst_input] using hf.shift
  have hgr : Δ ⊢[PRAAx] input g (sh S) (sh z) := by simpa only [Δ, sh, Fm.shift, Syn.shift, subst_input] using hg.shift
  have frr : Δ ⊢[PRAAx] realSamples f (sh y) := by simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realSamples] using fr.shift
  have grr : Δ ⊢[PRAAx] realSamples g (sh z) := by simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realSamples] using gr.shift
  have paid : Δ ⊢[PRAAx] namedCohortCaps f g (sh F) (sh X) (sh c) (sh b) (sh N) (sh k) (sh r)
      (sh R) (sh y) (sh S) (sh z) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_namedCohortCaps] using rows.shift
  simpa only [d, m, Δ, sh, p, Syn.shift, subst_scalarDet, subst_weightedGram, subst_stackedRows,
    PTm.subst_mul, PTm.subst_monus, PTm.subst_zero, subst_mixedVolumeData, subst_sampleBudget] using
    completion_envelope_at f g p (sh F) (sh X) (sh c) (sh b) (sh N) (sh k) (sh r) (sh R) (sh y) (sh S) (sh z)
      (Order.shift_one_le hb) (Order.shift_one_le hc) (Order.shift_le hr) hfr hgr frr grr paid

private theorem constant_real (a : PTm n) : Γ ⊢[PRAAx] realSamples constantF (embed a) := by
  refine .allI ?_
  let b := embed (Syn.shift a)
  have read := constant_at (Γ := Γ.map Fm.shift) (var 0) b
  simpa only [b, Syn.shift, subst_embed] using
    Prf.andI (GaussianRationalHorner.canonical_congr read (embed_canonical _))
      (RationalGaussianEmbedding.axis_congr read.eqSymm (embed_axis _))

/-- With a common exact scale, the original full determinant is
bounded by the exponential of the short and auxiliary charges used in
the terminal height argument. -/
theorem source_completion_against_exact_exponent (F X c b N k r D : PTm n) (a e : ZT n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le r k)
    (hD : Γ ⊢[PRAAx] le one D)
    (rows : let y := embed (normalize a D)
      let z := embed (normalize e D)
      Γ ⊢[PRAAx] namedCohortCaps constantF constantF F X c b N k r (U constantF y) y (U constantF z) z) :
    let d := scalarDet (weightedGram unitWeight (stackedRows F X c b N k) (b*c) k zero) k
    Γ ⊢[PRAAx] realOrder constantF GaussianSignedRealExponentialOrder.expF d
      (GaussianRealExponentialPositiveRepresentative.originalData (normalize (completionExponent k r a e) D)) := by
  intro d
  let y := embed (normalize a D)
  let z := embed (normalize e D)
  have h := named_source_completion_covolume constantF constantF F X c b N k r (U constantF y) y (U constantF z) z
    hb hc hr (exponential_input _ _ (constant_regular y)) (exponential_input _ _ (constant_regular z))
    (constant_real _) (constant_real _) rows
  exact completion_order_of_exponential_product constantF d k r D a e hD (constant_regular d) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceNamedCompletionCovolume
