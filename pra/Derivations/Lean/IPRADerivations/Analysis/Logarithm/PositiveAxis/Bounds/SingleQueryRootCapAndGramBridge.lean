import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramCompletion
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.BezoutSeparabilityAndGramGrid
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicDeterminantProduct
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalEmbeddedBound
import IPRADerivations.Foundations.SingleQuerySlackAndRankBounds

/-! # Single-query root-product caps, exact determinant bounds, and row-Gram bridges

Extracts and generalizes `DeterminantTenRootCap` (lines 59–239) and
`TerminalGramObservations.estimate` + `RowGramCompletion.paired` to arbitrary
arity `n` strictly outside `GRH/` with zero `GRH/` imports:
1. Single-query root-product ↔ exact determinant bound equivalence:
   `rootQuery`, `rootCapAt`, `determinant_with_slack`, `determinant_bound_of_single_cap`,
   `single_query_closed`, `cap_of_determinant_bound`, `norm_power_bound_of_single_cap`,
   `norm_power_bound_of_determinant_bound`, `norm_height_of_single_cap`,
   `height_budget_of_single_root_cap`, `height_budget_of_determinant_bound`,
   `lower_volume_of_single_root_cap`, and `paired_gram_metric_bound`.
2. `CorrectedGramData` bridges connecting single-query root caps bidirectionally to
   Wave 27's Bézout-certified separable solver grid:
   `signedArchimedean_of_single_root_cap`, `log_of_single_root_cap`,
   `determinant_bound_of_separable_grid`, and `single_root_cap_of_separable_grid`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.SingleQueryRootCapAndGramBridge

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicDeterminantProduct
  (determinant_product rootProduct tolerance)
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit)
open _root_.LeanProofs.IPRA.Analysis.GaussianFactorBudget
  (power_monotone_length power_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRealArithmetic (sign)
open _root_.LeanProofs.IPRA.Analysis.GaussianPositiveRationalLogarithm (sample)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded distanceBounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSlackRemoval
  (precision slack slack_removal_at)
open _root_.LeanProofs.IPRA.Analysis.GaussianRootSchedule
  (precision_ge_index tolerance_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (normHeightDenominator normHeightDenominator_pos normHeightNumerator paid_log_nonnegative)
open _root_.LeanProofs.IPRA.Analysis.RationalArgmin (rationalLE)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open _root_.LeanProofs.IPRA.Analysis.RationalDeterminantPrimeProduct
  (determinant_numerator_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicFiniteHeight
  (norm_finite_height primeCertificates)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm
  (embeddedMatrix multiplicationMatrix norm norm_embedding norm_nonzero_of_full_rank)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open _root_.LeanProofs.IPRA.Analysis.RationalValueBounds (upper)
open _root_.LeanProofs.IPRA.Analysis.RowGramCompletion (paired side)
open _root_.LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer (signedArchimedean)
open _root_.LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms
  (signedArchimedean_of_bounded)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorGram (crossGram)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (denominatorProduct numeratorProduct powerCaps)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation
  (completionHeightDifference)
open _root_.LeanProofs.IPRA.Foundations.SignedVolumeAndCompletionBudgets
  (completionCost heightBudget lowerVolume lower_volume_of_height_and_index rankFactor)
open _root_.LeanProofs.IPRA.Foundations.SingleQuerySlackAndRankBounds
  (le_strip_outer_zeros root_tolerance_scale_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Single-query root-product ↔ exact determinant bound equivalence
-- ============================================================================

/-- The explicit integer-gap precision query for `scalarDet A m`. -/
def rootQuery (A m U V K : PTm n) : PTm n :=
  precision (scalarDet A m) U V (succ K)

/-- A single root-product estimate at `rootQuery A m U V K`. -/
def rootCapAt (A m U V K : PTm n) : Fm PTm n :=
  slack (rootProduct A m (rootQuery A m U V K)) U V K (rootQuery A m U V K)

/-- Transferring a root-product estimate to `scalarDet A m` increases the slack by one. -/
theorem determinant_with_slack (A m U V K t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (hb : Γ ⊢[PRAAx] slack (rootProduct A m t) U V K t) :
    Γ ⊢[PRAAx] slack (scalarDet A m) U V (succ K) t := by
  let X := scalarDet A m
  let P := rootProduct A m t
  let T := tolerance A m t
  let D := pw two t
  have dt : Γ ⊢[PRAAx] le D T :=
    power_monotone_length _ _ _ (le_succ_self one) (precision_ge_index _ _ _ hm)
  have _dp : Γ ⊢[PRAAx] le one D := power_positive _ _ (le_succ_self one)
  have _tp : Γ ⊢[PRAAx] le one T := tolerance_positive _ _ _
  have closeness : Γ ⊢[PRAAx] distanceBounded X P V (V * D) := by
    ipra_radius_mono (determinant_product A m t hm) with [root_tolerance_scale_le V D T dt]
  unfold slack at hb ⊢
  ipra_metric_chain [closeness, hb]

/-- One finite root-product estimate yields the exact determinant bound. -/
theorem determinant_bound_of_single_cap (A m U V K : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] rootCapAt A m U V K) :
    Γ ⊢[PRAAx] bounded (scalarDet A m) U V :=
  slack_removal_at (scalarDet A m) U V (succ K) hv
    (determinant_with_slack A m U V K (rootQuery A m U V K) hm hv h)

/-- Closed object-language version of the single-query determinant rule. -/
theorem single_query_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (le one (var 1) ⟶ le one (var 3) ⟶
      rootCapAt (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      bounded (scalarDet (var 0) (var 1)) (var 2) (var 3)) :=
  closeUniv 5 (.impI (.impI (.impI
    (determinant_bound_of_single_cap _ _ _ _ _ Prf.hyp2 Prf.hyp1 Prf.hyp0))))

/-- Converse: an exact determinant bound gives the root-product query at slack one. -/
theorem cap_of_determinant_bound (A m U V t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] bounded (scalarDet A m) U V) :
    Γ ⊢[PRAAx] slack (rootProduct A m t) U V one t := by
  let X := scalarDet A m
  let P := rootProduct A m t
  let T := tolerance A m t
  let D := pw two t
  have dt : Γ ⊢[PRAAx] le D T :=
    power_monotone_length _ _ _ (le_succ_self one) (precision_ge_index _ _ _ hm)
  have _dp : Γ ⊢[PRAAx] le one D := power_positive _ _ (le_succ_self one)
  have _tp : Γ ⊢[PRAAx] le one T := tolerance_positive _ _ _
  have closeness : Γ ⊢[PRAAx] distanceBounded P X V (V * D) := by
    ipra_radius_mono (determinant_product A m t hm) with [root_tolerance_scale_le V D T dt]
  unfold slack
  ipra_metric_chain [closeness, h]

/-- The single-query root-product estimate supplies the cleared norm-power cap. -/
theorem norm_power_bound_of_single_cap (F G m S U V K : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] rootCapAt (embeddedMatrix F G m) m U V K) :
    Γ ⊢[PRAAx] signedArchimedean (norm F G m) S U V := by
  have rootBound := determinant_bound_of_single_cap _ _ _ _ _ hm hv h
  have nb : Γ ⊢[PRAAx] bounded (embed (norm F G m)) U V :=
    bound_congr (norm_embedding F G m).eqSymm (.eqRefl _) (.eqRefl _) rootBound
  exact signedArchimedean_of_bounded (norm F G m) S U V hv nb

/-- The cleared norm-power cap directly from an exact determinant bound. -/
theorem norm_power_bound_of_determinant_bound (F G m S U V : PTm n)
    (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] bounded (scalarDet (embeddedMatrix F G m) m) U V) :
    Γ ⊢[PRAAx] signedArchimedean (norm F G m) S U V :=
  signedArchimedean_of_bounded (norm F G m) S U V hv
    (bound_congr (norm_embedding F G m).eqSymm (.eqRefl _) (.eqRefl _) h)

/-- Finite product height bound from one single-query root-product estimate. -/
theorem norm_height_of_single_cap (F G T W C S m U V K : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (hx : Γ ⊢[PRAAx] nonzero (norm F G m))
    (coverage : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S m)
    (roots : Γ ⊢[PRAAx] rootCapAt (embeddedMatrix F G m) m U V K) :
    Γ ⊢[PRAAx] le (pw V S * denominatorProduct (powerCaps T C m) C)
      (pw U S * numeratorProduct (powerCaps T C m) C) :=
  norm_finite_height F G T W C S m (pw U S) (pw V S) hx coverage places
    (norm_power_bound_of_single_cap F G m S U V K hm hv roots)

/-- Lower `heightBudget` from one single-query root-product estimate and one log reading. -/
theorem height_budget_of_single_root_cap
    (F G T W C S m U V K p D N level ell r v H loss vp vm gp gm idx E err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (hrank : Γ ⊢[PRAAx] rank (embeddedMatrix F G m) m m ≐ m)
    (coverage : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S m)
    (roots : Γ ⊢[PRAAx] rootCapAt (embeddedMatrix F G m) m U V K)
    (pay : Γ ⊢[PRAAx] le (D + E * unit p) (((m * S) * err) * unit p))
    (read : Γ ⊢[PRAAx]
      upper (fstT (sample p (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)))
        (normalize (ZT.ofNat (m * S) * completionHeightDifference N level ell r v H loss vp vm gp gm idx) D)
        E D) :
    Γ ⊢[PRAAx] heightBudget N level ell r v H loss vp vm gp gm idx err := by
  have mass := determinant_numerator_positive (multiplicationMatrix F G m) m
    (norm_nonzero_of_full_rank F G m hrank)
  have product := norm_height_of_single_cap F G T W C S m U V K hm hv mass coverage places roots
  have positive : Γ ⊢[PRAAx] le one (normHeightDenominator T C S m V) :=
    normHeightDenominator_pos T C S m V hv
  have sign := paid_log_nonnegative (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)
    p D (m * S) E err _ positive product hD (Common.one_le_mul m S hm hs) pay read
  unfold heightBudget
  change Γ ⊢[PRAAx] le (zero + (v * H + two * r * gp + vm + zero))
    (vp + two * idx + completionCost N level ell r v + v * (ell + loss) + two * r * gm + err + zero) at sign
  exact le_congr (by ipra_ring) (by ipra_ring) sign

/-- Lower `heightBudget` from one exact determinant bound and one log reading. -/
theorem height_budget_of_determinant_bound
    (F G T W C S m U V p D N level ell r v H loss vp vm gp gm idx E err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (hrank : Γ ⊢[PRAAx] rank (embeddedMatrix F G m) m m ≐ m)
    (coverage : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S m)
    (detBound : Γ ⊢[PRAAx] bounded (scalarDet (embeddedMatrix F G m) m) U V)
    (pay : Γ ⊢[PRAAx] le (D + E * unit p) (((m * S) * err) * unit p))
    (read : Γ ⊢[PRAAx]
      upper (fstT (sample p (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)))
        (normalize (ZT.ofNat (m * S) * completionHeightDifference N level ell r v H loss vp vm gp gm idx) D)
        E D) :
    Γ ⊢[PRAAx] heightBudget N level ell r v H loss vp vm gp gm idx err :=
  height_budget_of_single_root_cap F G T W C S m U V one p D N level ell r v H loss vp vm gp gm idx E err
    hm hs hv hD hrank coverage places
    (cap_of_determinant_bound (embeddedMatrix F G m) m U V (rootQuery (embeddedMatrix F G m) m U V one)
      hm hv detBound) pay read

/-- Lower volume bound directly from one single-query root-product estimate. -/
theorem lower_volume_of_single_root_cap
    (F G T W C S m U V K p D N level ell r v H loss vp vm gp gm idx E err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (hrank : Γ ⊢[PRAAx] rank (embeddedMatrix F G m) m m ≐ m)
    (coverage : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S m)
    (roots : Γ ⊢[PRAAx] rootCapAt (embeddedMatrix F G m) m U V K)
    (pay : Γ ⊢[PRAAx] le (D + E * unit p) (((m * S) * err) * unit p))
    (read : Γ ⊢[PRAAx]
      upper (fstT (sample p (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)))
        (normalize (ZT.ofNat (m * S) * completionHeightDifference N level ell r v H loss vp vm gp gm idx) D)
        E D)
    (hrv : Γ ⊢[PRAAx] le r v)
    (hrank_frac : Γ ⊢[PRAAx] le (rankFactor N level * v) ((rankFactor N level + one) * r))
    (hlvl : Γ ⊢[PRAAx] le ell loss)
    (hidx : Γ ⊢[PRAAx] le idx (num 3 * v * loss)) :
    Γ ⊢[PRAAx] lowerVolume r v H loss vp vm gp gm err :=
  lower_volume_of_height_and_index N level ell r v H loss vp vm gp gm idx err
    hrv hrank_frac hlvl hidx
    (height_budget_of_single_root_cap F G T W C S m U V K p D N level ell r v H loss vp vm gp gm idx E err
      hm hs hv hD hrank coverage places roots pay read)

/-- Chain paired row-Gram completion bounds (`RowGramCompletion.paired`) with a nearby metric estimate. -/
theorem paired_gram_metric_bound (w : PTm 2) (A B b N r x L M U V y K D : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r N)
    (hm : Γ ⊢[PRAAx] sign M) (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] side w A b N r x L M)
    (right : Γ ⊢[PRAAx] side w B b N r x L M)
    (price : Γ ⊢[PRAAx] rationalLE (multiply L (power M (monus N r))) (normalize (ZT.ofNat U) V))
    (near : Γ ⊢[PRAAx] distanceBounded y (scalarDet (crossGram w A B b N x) N) K D) :
    Γ ⊢[PRAAx] bounded y (U * D + K * V) (V * D) := by
  have cap := paired w A B b N r x L M U V hb hr hm hv left right price
  ipra_metric_chain [near, cap]

#print axioms determinant_with_slack
#print axioms determinant_bound_of_single_cap
#print axioms single_query_closed
#print axioms cap_of_determinant_bound
#print axioms norm_power_bound_of_single_cap
#print axioms norm_power_bound_of_determinant_bound
#print axioms norm_height_of_single_cap
#print axioms height_budget_of_single_root_cap
#print axioms height_budget_of_determinant_bound
#print axioms lower_volume_of_single_root_cap
#print axioms paired_gram_metric_bound

end LeanProofs.IPRA.Analysis.SingleQueryRootCapAndGramBridge

-- ============================================================================
-- Section 2: `CorrectedGramData` single-query root-cap ↔ separable-grid bridge
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (GramRates toGramRates toGramRates_under_padded_arch)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound log_of_power_cap)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (embeddedMatrix norm_embedding)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.SharedGridCorrectedGramNorms (gridMesh)
open _root_.LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer
  (placeCeilingBottom placeCeilingTop signedArchimedean)
open _root_.LeanProofs.IPRA.Analysis.SingleQueryRootCapAndGramBridge
  (cap_of_determinant_bound determinant_bound_of_single_cap rootCapAt)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : CorrectedGramData n)

/-- Deduce `signedArchimedean` on `a.q r` from one single-query root-product estimate. -/
theorem signedArchimedean_of_single_root_cap (r S D K : PTm n) (b : HeightBudget n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hD : Γ ⊢[PRAAx] le one D)
    (hcap :
      let z := toGramRates b D (a.auxiliary r)
      Γ ⊢[PRAAx] rootCapAt (embeddedMatrix a.F (a.H r) a.degree) a.degree
        (pw (z.numerator a.columnCount r) a.degree)
        (pw (z.denominator a.columnCount r) a.degree) K) :
    Γ ⊢[PRAAx] signedArchimedean (a.q r) S
      (placeCeilingTop D a.degree (b.padded.arch (a.auxiliary r)))
      (placeCeilingBottom D a.degree (b.padded.arch (a.auxiliary r))) := by
  let z := toGramRates b D (a.auxiliary r)
  have hpos := _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets.toGramRates_positive
    b D (a.auxiliary r) hD
  have hv := pw_one_le (gramRates_denominator_positive z a.columnCount r hpos) a.degree
  have hdet := determinant_bound_of_single_cap _ _ _ _ K hm hv hcap
  have hnb := bound_congr (norm_embedding a.F (a.H r) a.degree).eqSymm (.eqRefl _) (.eqRefl _) hdet
  exact signedArchimedean_of_rate_cap (a.q r) S a.degree _ _ D (b.padded.arch (a.auxiliary r))
    hD (toGramRates_under_padded_arch b a.columnCount r D hD) hnb

/-- Deduce `logBound` on `a.q r` from one single-query root-product estimate. -/
theorem log_of_single_root_cap (r P_log D K : PTm n) (b : HeightBudget n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hD : Γ ⊢[PRAAx] le one D)
    (nz : Γ ⊢[PRAAx] nonzero (a.q r))
    (hcap :
      let z := toGramRates b D (a.auxiliary r)
      Γ ⊢[PRAAx] rootCapAt (embeddedMatrix a.F (a.H r) a.degree) a.degree
        (pw (z.numerator a.columnCount r) a.degree)
        (pw (z.denominator a.columnCount r) a.degree) K) :
    Γ ⊢[PRAAx] logBound (a.q r) P_log D
      (ZT.ofNat (a.degree * P_log) * b.padded.arch (a.auxiliary r)) := by
  let z := toGramRates b D (a.auxiliary r)
  have hpos := _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets.toGramRates_positive
    b D (a.auxiliary r) hD
  have hv := pw_one_le (gramRates_denominator_positive z a.columnCount r hpos) a.degree
  have hdet := determinant_bound_of_single_cap _ _ _ _ K hm hv hcap
  have hnb := bound_congr (norm_embedding a.F (a.H r) a.degree).eqSymm (.eqRefl _) (.eqRefl _) hdet
  exact log_of_power_cap a.degree P_log hD nz hnb
    (toGramRates_under_padded_arch b a.columnCount r D hD)

/-- Exact determinant bound from separated factor caps on the Bézout-certified solver grid. -/
theorem determinant_bound_of_separable_grid (r K_gram E W : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (pos : Γ ⊢[PRAAx] z.positive)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (h : Γ ⊢[PRAAx] a.separableCaps r K_gram E W z) :
    let P := a.separableBudget r K_gram E W z
    let t := a.separableClock r K_gram z
    Γ ⊢[PRAAx] le E (gridMesh P t) ⋏
      bounded (scalarDet (embeddedMatrix a.F (a.H r) a.degree) a.degree)
        (pw (z.numerator a.columnCount r) a.degree)
        (pw (z.denominator a.columnCount r) a.degree) := by
  intro P t
  have hn := a.norms_of_separable_grid r K_gram E W z hm pos sep h
  have hnb := a.bounded_at_rates r z hm pos hn.andE₂
  exact .andI hn.andE₁
    (bound_congr (norm_embedding a.F (a.H r) a.degree) (.eqRefl _) (.eqRefl _) hnb)

/-- Single-query root-product estimate (at slack one) from Wave 27's separable solver grid. -/
theorem single_root_cap_of_separable_grid (r K_gram E W : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (pos : Γ ⊢[PRAAx] z.positive)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (h : Γ ⊢[PRAAx] a.separableCaps r K_gram E W z) :
    let P := a.separableBudget r K_gram E W z
    let t := a.separableClock r K_gram z
    Γ ⊢[PRAAx] le E (gridMesh P t) ⋏
      rootCapAt (embeddedMatrix a.F (a.H r) a.degree) a.degree
        (pw (z.numerator a.columnCount r) a.degree)
        (pw (z.denominator a.columnCount r) a.degree) one := by
  intro P t
  have hdet := a.determinant_bound_of_separable_grid r K_gram E W z hm pos sep h
  have hv := pw_one_le (gramRates_denominator_positive z a.columnCount r pos) a.degree
  exact .andI hdet.andE₁ (cap_of_determinant_bound _ _ _ _ _ hm hv hdet.andE₂)

#print axioms signedArchimedean_of_single_root_cap
#print axioms log_of_single_root_cap
#print axioms determinant_bound_of_separable_grid
#print axioms single_root_cap_of_separable_grid

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
