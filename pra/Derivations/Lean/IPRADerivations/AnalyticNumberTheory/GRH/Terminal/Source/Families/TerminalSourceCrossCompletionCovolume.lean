import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceNamedCompletionCovolume
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalCrossGramCauchySchwarz

/-! # The cross determinant of the two completed source row families

Bound each actual self Gram by the two named completion stages. A
common rational archimedean cap then bounds the cross determinant.
This is the finite inequality used at paired conjugate places.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceCrossCompletionCovolume

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNameArithmetic (multiplyF)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianNamedRealOrderTransport (precision upperSlack remove_upper_slack)
open GaussianRadiusExponentialName (input)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianScalarDeterminant (scalarDet)
open GaussianSignedNameExponentialOrder (realSamples)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open RationalValueBounds (upper upper_congr upper_two_errors_same order_of_upper_zero)
open TerminalCrossGramCauchySchwarz (cross_gram_bound_of_self_caps)
open TerminalRowMinorGram (crossGram)
open TerminalRowWeightedGram (weightedGram)
open TerminalSourceNamedCompletionCovolume (mixedVolumeData named_source_completion_covolume)
open TerminalSourceSampledCompletionCovolume (namedCohortCaps)
open TerminalSourceShortNorm (stackedRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

private theorem constant_order_read (x U V : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] realOrder constantF constantF x (embed (normalize (ZT.ofNat U) V))) :
    Γ ⊢[PRAAx] rationalLE (fstT x) (normalize (ZT.ofNat U) V) := by
  let q := normalize (ZT.ofNat U) V
  let p := precision (fstT x) q one two
  have cmp := real_order_at constantF constantF x (embed q) p p h
  have read := (congrFst (constant_at (Γ := Γ) p (embed q))).eqTrans
    ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point q (RationalNormalForm.normalize_well_formed _ _ hV)))
  have v : Γ ⊢[PRAAx] upper (fstT x) q two (unit p) :=
    upper_two_errors_same (unit_positive p)
      (upper_congr (congrFst (constant_at p x)) read (.eqRefl _) (.eqRefl _) cmp)
  have slack : Γ ⊢[PRAAx] upperSlack (fstT x) q zero one two p :=
    upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring) v
  exact order_of_upper_zero (le_refl one) (remove_upper_slack (fstT x) q zero one two slack)

/-- An archimedean rational ceiling for the actual mixed exponential
bound also bounds the absolute cross determinant of the corresponding
original stacked Weyl rows. -/
theorem source_cross_completion_covolume (f g : PR 2) (F X X' c b N k r R y S z U V : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le r k)
    (hV : Γ ⊢[PRAAx] le one V)
    (hf : Γ ⊢[PRAAx] input f R y) (hg : Γ ⊢[PRAAx] input g S z)
    (fr : Γ ⊢[PRAAx] realSamples f y) (gr : Γ ⊢[PRAAx] realSamples g z)
    (left : Γ ⊢[PRAAx] namedCohortCaps f g F X c b N k r R y S z)
    (right : Γ ⊢[PRAAx] namedCohortCaps f g F X' c b N k r R y S z)
    (arch : Γ ⊢[PRAAx] realOrder (multiplyF (expF f) (expF g)) constantF
      (mixedVolumeData f g k r R y S z) (embed (normalize (ZT.ofNat U) V))) :
    let A := stackedRows F X c b N k
    let B := stackedRows F X' c b N k
    Γ ⊢[PRAAx] bounded (scalarDet (crossGram unitWeight A B (b*c) k zero) k) U V := by
  intro A B
  have bound (X : PTm n) (rows : Γ ⊢[PRAAx] namedCohortCaps f g F X c b N k r R y S z) :
      Γ ⊢[PRAAx] rationalLE (fstT (scalarDet (weightedGram unitWeight (stackedRows F X c b N k) (b*c) k zero) k))
        (normalize (ZT.ofNat U) V) :=
    constant_order_read _ U V hV (order_trans constantF (multiplyF (expF f) (expF g)) constantF _ _ _
      (named_source_completion_covolume f g F X c b N k r R y S z hb hc hr hf hg fr gr rows) arch)
  exact cross_gram_bound_of_self_caps unitWeight A B (b*c) k zero U V (positive_product _ _ hb hc) hV
    (bound X left) (bound X' right)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceCrossCompletionCovolume
