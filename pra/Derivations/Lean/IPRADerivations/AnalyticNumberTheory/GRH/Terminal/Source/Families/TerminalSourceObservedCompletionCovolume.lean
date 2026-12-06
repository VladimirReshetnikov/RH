import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceNamedCompletionCovolume
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortObserver

/-! # The mixed bound on the original completed determinant name

Use the original clock for the class-coordinate observations and
filling rows. At each query the named bound uses that exact Gram
sample, and the independent-clock order follows from its envelope.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceObservedCompletionCovolume

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianBoundedIntegerExponentialSample (stage_input)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNameArithmetic (multiplyF multiply_fast)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianNamedRealOrderEnvelope (order_from_envelope)
open GaussianRadiusExponentialName (input name_regular subst_input)
open GaussianRationalHorner (positive_product canonical_congr)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical)
open GaussianSignedNameExponentialOrder (realSamples subst_realSamples)
open RationalGaussianEmbedding (axis_congr embed_axis)
open RationalValueBounds (upper_congr upper_two_errors_same)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowGramVariation (entriesBounded unit_weights_bounded)
open TerminalRowWeightedGram (weightedGram)
open TerminalSourceNamedCompletionCovolume (mixedVolumeData subst_mixedVolumeData named_source_completion_covolume)
open TerminalSourceSampledCompletionCovolume (namedCohortCaps)
open TerminalSourceShortNorm (stackedRows)
open TerminalSourceShortObserver (tables rowData subst_rowData sourceClock subst_sourceClock stacked_observations source_sample_at)
open TerminalSourceShortRowsVariation (classEntriesBounded classEntriesClose)
open TerminalWeightedGramNamedCovolume (volumeData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

def completionObserverF (a : PR 2) : PR 2 := TerminalWeightedGramObserver.nameF (tables a) unitWeight

def completionObserverData (F c b N k S R C z : PTm n) : PTm n :=
  TerminalWeightedGramObserver.data (b*c) k zero (sourceClock b c N k S R C) (rowData F c b N k z)

ipra_subst completionObserverData [TerminalWeightedGramObserver.subst_data, subst_sourceClock, subst_rowData,
  PTm.subst_mul, PTm.subst_zero]

set_option maxHeartbeats 1300000 in
/-- The actual cofinal Gram observer retains both short and auxiliary
exponential caps at the original class observation clock. -/
theorem observed_source_completion_covolume (a f g : PR 2) (F c b N k r S R C z A y B w : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le r k)
    (fill : Γ ⊢[PRAAx] entriesBounded F b N S)
    (hf : Γ ⊢[PRAAx] input f A y) (hg : Γ ⊢[PRAAx] input g B w)
    (fr : Γ ⊢[PRAAx] realSamples f y) (gr : Γ ⊢[PRAAx] realSamples g w)
    (bound : Γ.map Fm.shift ⊢[PRAAx] classEntriesBounded (ap2 a (var 0) (Syn.shift z))
      (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift R))
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] classEntriesClose
      (ap2 a (var 1) (Syn.shift (Syn.shift z))) (ap2 a (var 0) (Syn.shift (Syn.shift z)))
      (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift k))
      (Syn.shift (Syn.shift C)*(unit (var 1)+unit (var 0))) (unit (var 1)*unit (var 0)))
    (caps : Γ.map Fm.shift ⊢[PRAAx] namedCohortCaps f g (Syn.shift F)
      (ap2 a (var 0+Syn.shift (sourceClock b c N k S R C)) (Syn.shift z)) (Syn.shift c)
      (Syn.shift b) (Syn.shift N) (Syn.shift k) (Syn.shift r) (Syn.shift A) (Syn.shift y) (Syn.shift B) (Syn.shift w)) :
    let d := completionObserverData F c b N k S R C z
    Γ ⊢[PRAAx] pointCN (completionObserverF a) d ⋏ (realSamples (completionObserverF a) d ⋏
      realOrder (completionObserverF a) (multiplyF (expF f) (expF g)) d (mixedVolumeData f g k r A y B w)) := by
  intro d
  let m := monus k r
  let V := volumeData r A y
  let W := volumeData m B w
  have obs := stacked_observations a F c b N k S R C z hb fill bound error
  have reg := TerminalWeightedGramObserver.name_regular (tables a) unitWeight (b*c) k zero (N*(S*R)) one (N*(S*C))
    (rowData F c b N k z) obs.andE₁ obs.andE₂ (unit_weights_bounded _ _)
  refine .andI reg (.andI ?_ ?_)
  · refine .allI ?_
    let Δ := Γ.map Fm.shift
    let sh (v : PTm n) := Syn.shift v
    let p : PTm (n+1) := var 0
    let X := ap2 a (p+sourceClock (sh b) (sh c) (sh N) (sh k) (sh S) (sh R) (sh C)) (sh z)
    let Y := stackedRows (sh F) X (sh c) (sh b) (sh N) (sh k)
    let G := weightedGram unitWeight Y (sh b*sh c) (sh k) zero
    have read := source_sample_at (Γ := Δ) a p (sh F) (sh c) (sh b) (sh N) (sh k) (sh S) (sh R) (sh C) (sh z)
    have real := (weighted_gram_real_nonnegative (Γ := Δ) unitWeight Y (sh b*sh c) (sh k) zero
      (positive_product _ _ (Order.shift_one_le hb) (Order.shift_one_le hc))).andE₁
    have can := canonical_congr read (scalar_det_canonical G (sh k))
    have axis := axis_congr (read.eqTrans real).eqSymm (embed_axis _)
    simpa only [d, completionObserverF, completionObserverData, Δ, sh, p, Syn.shift, X, Y, G,
      TerminalWeightedGramObserver.subst_data, subst_sourceClock, subst_rowData, PTm.subst_mul, PTm.subst_zero]
      using Prf.andI can axis
  · have fs := name_regular _ _ _ (stage_input f (succ r) r A y hf (le_succ_self r))
    have gs := name_regular _ _ _ (stage_input g (succ m) m B w hg (le_succ_self m))
    apply order_from_envelope (completionObserverF a) (multiplyF (expF f) (expF g))
      d (mixedVolumeData f g k r A y B w) two reg (multiply_fast (expF f) (expF g) V W fs gs)
    refine .allI ?_
    let Δ := Γ.map Fm.shift
    let sh (v : PTm n) := Syn.shift v
    let p : PTm (n+1) := var 0
    let X := ap2 a (p+sourceClock (sh b) (sh c) (sh N) (sh k) (sh S) (sh R) (sh C)) (sh z)
    let T := mixedVolumeData f g (sh k) (sh r) (sh A) (sh y) (sh B) (sh w)
    let det := scalarDet (weightedGram unitWeight (stackedRows (sh F) X (sh c) (sh b) (sh N) (sh k))
      (sh b*sh c) (sh k) zero) (sh k)
    have hfs : Δ ⊢[PRAAx] input f (sh A) (sh y) := by simpa only [Δ, sh, Fm.shift, Syn.shift, subst_input] using hf.shift
    have hgs : Δ ⊢[PRAAx] input g (sh B) (sh w) := by simpa only [Δ, sh, Fm.shift, Syn.shift, subst_input] using hg.shift
    have frs : Δ ⊢[PRAAx] realSamples f (sh y) := by simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realSamples] using fr.shift
    have grs : Δ ⊢[PRAAx] realSamples g (sh w) := by simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realSamples] using gr.shift
    have capsAtClock : Δ ⊢[PRAAx] namedCohortCaps f g (sh F) X (sh c) (sh b) (sh N) (sh k) (sh r)
        (sh A) (sh y) (sh B) (sh w) := by
      simpa only [Δ, X, sh, p, Syn.shift, subst_sourceClock] using caps
    have ord : Δ ⊢[PRAAx] realOrder constantF (multiplyF (expF f) (expF g)) det T :=
      named_source_completion_covolume f g (sh F) X (sh c) (sh b) (sh N) (sh k) (sh r) (sh A) (sh y) (sh B) (sh w)
        (Order.shift_one_le hb) (Order.shift_one_le hc) (Order.shift_le hr) hfs hgs frs grs capsAtClock
    have read := source_sample_at (Γ := Δ) a p (sh F) (sh c) (sh b) (sh N) (sh k) (sh S) (sh R) (sh C) (sh z)
    have exactRead := (congrFst (constant_at (Γ := Δ) p det)).eqTrans (congrFst read).eqSymm
    have row := upper_two_errors_same (unit_positive p)
      (upper_congr exactRead (.eqRefl _) (.eqRefl _) (.eqRefl _) (real_order_at _ _ _ _ p p ord))
    simpa only [d, Δ, sh, p, X, T, Syn.shift, completionObserverF, completionObserverData,
      TerminalWeightedGramObserver.subst_data, subst_sourceClock, subst_rowData, subst_mixedVolumeData,
      PTm.subst_mul, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero] using row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceObservedCompletionCovolume
