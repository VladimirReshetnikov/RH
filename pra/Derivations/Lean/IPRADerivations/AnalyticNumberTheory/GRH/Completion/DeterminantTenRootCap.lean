import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionNormHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScalarElevenProducer

/-!
# One finite root-product query for the determinant and height consumers

The declarations from `query` to `height_budget_of_single_root_cap` are those of
`lean/TerminalFiniteRootCap.lean` in the external report
`docs/reports/external_research_2026-12-10/determinant_audit_b` (written against commit
161683ec208cf08df64e35d3e159e0d74dd7407f without a Lean toolchain). Only the module and namespace
names were changed; every proof elaborated as received. They reproduce the finite steps of
`GaussianCharacteristicDeterminantProduct.determinant_bound`,
`RationalMonicArchimedeanBound.norm_power_bound`, `RationalMonicHeightFromRootProducts.norm_height`
and `TerminalCompletionNormHeight.height_budget_of_full_rank_norm` with the universal premise
`rootProductBounds` replaced by its instance `capAt` at the precision
`GaussianRationalSlackRemoval.precision` that `slack_removal_at` uses.

The two sections after them were added when the report was checked (see their headings).

Not proved here: the single root-product cap, the full rank, the denominator coverage, the prime
certificates and the logarithm reading at terminal data; the arithmetic completion is not constructed.
The logarithm was already read at one precision in `height_budget_of_full_rank_norm`; relative to that
theorem only the hypothesis `roots` changes.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open GaussianCharacteristicDeterminantProduct (rootProduct tolerance determinant_product)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded bounded_to_cleared)
open GaussianRationalDistanceOrder (distance_radius_mono norm_from_distance_same)
open GaussianRationalReciprocal (bound_congr bounded_power)
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalSlackRemoval (slack precision slack_removal_at)
open RationalMonicScalarNorm (norm norm_embedding embeddedMatrix multiplicationMatrix norm_nonzero_of_full_rank)
open RationalGaussianEmbedding (embed embed_represents native)
open RationalScalarPowerGaussianEmbedding (power power_embedding)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open RationalMonicFiniteHeight (primeCertificates norm_finite_height)
open ComplexLogarithmRemainder (normSq normSq_eval)
open GaussianCoefficientNameBounds (unit)
open GaussianPositiveRationalLogarithm (sample)
open RationalIntegerNormalization (normalize)
open RationalValueBounds (upper)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (capDenominator subst_capDenominator powerCaps numeratorProduct denominatorProduct)
open TerminalLongFormBudget (heightBudget completionCost)
open TerminalCompletionNormHeight
  (normHeightNumerator normHeightDenominator completionHeightDifference paid_log_nonnegative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual finite query. For z=det(A), d=rawDen(z), it is
`2*U*(K+1)*V*d^2+(K+1)^2*V^2*d^2`. -/
def query (A m U V K : PTm n) : PTm n :=
  precision (scalarDet A m) U V (succ K)

/-- Only one root-product estimate, at the explicit integer-gap query. -/
def capAt (A m U V K : PTm n) : Fm PTm n :=
  slack (rootProduct A m (query A m U V K)) U V K (query A m U V K)

/-- The finite determinant/root-product approximation increases the slack
coefficient by one. This reproduces the source's private finite lemma. -/
theorem determinant_with_slack (A m U V K t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (hb : Γ ⊢[PRAAx] slack (rootProduct A m t) U V K t) :
    Γ ⊢[PRAAx] slack (scalarDet A m) U V (succ K) t := by
  let X := scalarDet A m
  let P := rootProduct A m t
  let T := tolerance A m t
  let D := pw two t
  have dt : Γ ⊢[PRAAx] le D T :=
    GaussianFactorBudget.power_monotone_length _ _ _ (le_succ_self one)
      (GaussianRootSchedule.precision_ge_index _ _ _ hm)
  have dp : Γ ⊢[PRAAx] le one D := GaussianFactorBudget.power_positive _ _ (le_succ_self one)
  have tp : Γ ⊢[PRAAx] le one T := GaussianRootSchedule.tolerance_positive _ _ _
  have common := positive_product V D hv dp
  have closeness := distance_radius_mono X P one T V (V*D) tp common
    (le_congr (one_mul _).eqSymm (.eqRefl _) (mul_le_mul_left V dt))
    (determinant_product A m t hm)
  have joined : Γ ⊢[PRAAx] bounded X (V+(U*D+K*V)) (V*D) :=
    norm_from_distance_same common closeness hb
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) joined

/-- The universal root-product schema is not needed by this consumer. -/
theorem determinant_bound_of_single_cap (A m U V K : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] capAt A m U V K) :
    Γ ⊢[PRAAx] bounded (scalarDet A m) U V :=
  slack_removal_at (scalarDet A m) U V (succ K) hv
    (determinant_with_slack A m U V K (query A m U V K) hm hv h)

/-- The closed object-language version of the one-query determinant rule. -/
theorem single_query_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (le one (var 1) ⟶ le one (var 3) ⟶
      capAt (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      bounded (scalarDet (var 0) (var 1)) (var 2) (var 3)) :=
  closeUniv 5 (.impI (.impI (.impI
    (determinant_bound_of_single_cap _ _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))

/-- Clear a rational norm bound. The proof is copied from the source's
private `RationalMonicArchimedeanBound.cleared_bound`. -/
theorem cleared_bound (q U V : PTm n) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] bounded (embed q) U V) :
    Γ ⊢[PRAAx] le (V*zabs (numeratorOf q)) (U*denominatorOf q) := by
  have e : Γ ⊢[PRAAx] normSq (native (numeratorOf q)) ≐
      zabs (numeratorOf q)*zabs (numeratorOf q) := by
    apply deriveNat
    rw [normSq_eval,zabs_sq]
    simp only [native,ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring
  have hs := bounded_to_cleared _ _ _ _ _ (RationalArgmin.denominator_positive q)
    hv (embed_represents q) h
  have lhs : Γ ⊢[PRAAx] (V*V)*normSq (native (numeratorOf q)) ≐
      (V*zabs (numeratorOf q))*(V*zabs (numeratorOf q)) :=
    (congrMul (.eqRefl _) e).eqTrans (by ipra_ring)
  exact Common.le_of_sq_le (le_congr lhs (by ipra_ring) hs)

/-- The one-query determinant bound supplies the exact norm-power cap. -/
theorem norm_power_bound_of_single_cap (F G m S U V K : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] capAt (embeddedMatrix F G m) m U V K) :
    Γ ⊢[PRAAx] le (pw V S*zabs (numeratorOf (power (norm F G m) S)))
      (pw U S*denominatorOf (power (norm F G m) S)) := by
  have rootBound := determinant_bound_of_single_cap _ _ _ _ _ hm hv h
  have normBound := bound_congr (norm_embedding F G m).eqSymm (.eqRefl _) (.eqRefl _) rootBound
  have powerBound := bounded_power _ _ _ S hv normBound
  exact cleared_bound _ _ _ (GaussianFactorBudget.power_positive _ _ hv)
    (bound_congr (power_embedding (norm F G m) S).eqSymm (.eqRefl _) (.eqRefl _) powerBound)

/-- The finite product formula now needs only the one-query root cap. -/
theorem norm_height_of_single_cap (F G T W C S m U V K : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (hx : Γ ⊢[PRAAx] nonzero (norm F G m))
    (coverage : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S m)
    (roots : Γ ⊢[PRAAx] capAt (embeddedMatrix F G m) m U V K) :
    Γ ⊢[PRAAx] le (pw V S*denominatorProduct (powerCaps T C m) C)
      (pw U S*numeratorProduct (powerCaps T C m) C) :=
  norm_finite_height F G T W C S m (pw U S) (pw V S) hx coverage places
    (norm_power_bound_of_single_cap F G m S U V K hm hv roots)

private theorem denominator_product_positive (T C : PTm n) :
    Γ ⊢[PRAAx] le one (denominatorProduct T C) := by
  let f : PTm 2 := capDenominator (var 1) (var 0)
  refine prod_one_le_bounded f T C (.allI (.impI ?_))
  simpa only [f,inst2,subst_capDenominator,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero,capDenominator,PTm.subst_succ,subst_sndT,
    LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry] using
    Common.one_le_succ (sndT (LeanProofs.IPRA.Foundations.MasterCertificate.entry
      (Syn.shift T) (var 0)))

/-- A fully finite lower-height contract: one root-product estimate, a
bounded prime-certificate schema, and one explicit logarithm reading.
The remaining hypotheses are exactly the algebraic/full-rank and error
conditions used in the original height consumer. -/
theorem height_budget_of_single_root_cap
    (F G T W C S m U V K p D N level ell r v H loss vp vm gp gm idx E err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (rank : Γ ⊢[PRAAx]
      GaussianRationalRankNullityCriterion.rank (embeddedMatrix F G m) m m ≐ m)
    (coverage : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S m)
    (roots : Γ ⊢[PRAAx] capAt (embeddedMatrix F G m) m U V K)
    (pay : Γ ⊢[PRAAx] le (D+E*unit p) (((m*S)*err)*unit p))
    (read : Γ ⊢[PRAAx]
      upper (fstT (sample p (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)))
        (normalize (ZT.ofNat (m*S)*completionHeightDifference N level ell r v H loss vp vm gp gm idx) D)
        E D) :
    Γ ⊢[PRAAx] heightBudget N level ell r v H loss vp vm gp gm idx err := by
  have mass := RationalDeterminantPrimeProduct.determinant_numerator_positive (multiplicationMatrix F G m) m
    (norm_nonzero_of_full_rank F G m rank)
  have product := norm_height_of_single_cap F G T W C S m U V K hm hv mass coverage places roots
  have positive : Γ ⊢[PRAAx] le one (normHeightDenominator T C S m V) :=
    Common.one_le_mul _ _ (pw_one_le hv S) (denominator_product_positive (powerCaps T C m) C)
  have sign := paid_log_nonnegative (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)
    p D (m*S) E err _ positive product hD (Common.one_le_mul m S hm hs) pay read
  unfold heightBudget
  change Γ ⊢[PRAAx] le (zero+(v*H+two*r*gp+vm+zero))
    (vp+two*idx+completionCost N level ell r v+v*(ell+loss)+two*r*gm+err+zero) at sign
  exact le_congr (by ipra_ring) (by ipra_ring) sign

/-! ## Added in the check of the report: the query is equivalent to the exact determinant bound

The declarations above are the report's. The three below were added when the file was compiled.
`cap_of_determinant_bound` is the converse of `determinant_bound_of_single_cap` at slack one and at
every precision `t`: the exact rational bound `|det A| ≤ U/V` gives the root-product query. Hence the
single query (and, precision by precision, the universal premise `rootProductBounds`) carries the same
information as the one inequality `bounded (scalarDet A m) U V` on the literal determinant, and the
height consumer can be stated with that inequality (`height_budget_of_determinant_bound`). -/

/-- An exact determinant bound gives the root-product query at every precision, with slack one. -/
theorem cap_of_determinant_bound (A m U V t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] bounded (scalarDet A m) U V) :
    Γ ⊢[PRAAx] slack (rootProduct A m t) U V one t := by
  let X := scalarDet A m
  let P := rootProduct A m t
  let T := tolerance A m t
  let D := pw two t
  have dt : Γ ⊢[PRAAx] le D T :=
    GaussianFactorBudget.power_monotone_length _ _ _ (le_succ_self one)
      (GaussianRootSchedule.precision_ge_index _ _ _ hm)
  have dp : Γ ⊢[PRAAx] le one D := GaussianFactorBudget.power_positive _ _ (le_succ_self one)
  have tp : Γ ⊢[PRAAx] le one T := GaussianRootSchedule.tolerance_positive _ _ _
  have common := positive_product V D hv dp
  have closeness := distance_radius_mono X P one T V (V*D) tp common
    (le_congr (one_mul _).eqSymm (.eqRefl _) (mul_le_mul_left V dt))
    (determinant_product A m t hm)
  have reversed := GaussianRationalDistanceOrder.distance_symmetric X P V (V*D) common closeness
  have scaled : Γ ⊢[PRAAx] bounded X (U*D) (V*D) :=
    GaussianCoefficientNameBounds.bounded_radius_mono X U V (U*D) (V*D) hv common
      (le_congr (.eqRefl _) (by ipra_ring) (le_refl (U*(V*D)))) h
  have joined : Γ ⊢[PRAAx] bounded P (V+U*D) (V*D) := norm_from_distance_same common reversed scaled
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) joined

/-- The norm-power cap from the exact bound on the determinant of the multiplication matrix. -/
theorem norm_power_bound_of_determinant_bound (F G m S U V : PTm n)
    (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] bounded (scalarDet (embeddedMatrix F G m) m) U V) :
    Γ ⊢[PRAAx] le (pw V S*zabs (numeratorOf (power (norm F G m) S)))
      (pw U S*denominatorOf (power (norm F G m) S)) := by
  have normBound := bound_congr (norm_embedding F G m).eqSymm (.eqRefl _) (.eqRefl _) h
  have powerBound := bounded_power _ _ _ S hv normBound
  exact cleared_bound _ _ _ (GaussianFactorBudget.power_positive _ _ hv)
    (bound_congr (power_embedding (norm F G m) S).eqSymm (.eqRefl _) (.eqRefl _) powerBound)

/-- The height row with the archimedean premise stated as one exact inequality on the determinant of
the multiplication matrix: no root product and no precision occur in the hypotheses. -/
theorem height_budget_of_determinant_bound
    (F G T W C S m U V p D N level ell r v H loss vp vm gp gm idx E err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S)
    (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (rank : Γ ⊢[PRAAx]
      GaussianRationalRankNullityCriterion.rank (embeddedMatrix F G m) m m ≐ m)
    (coverage : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S m)
    (detBound : Γ ⊢[PRAAx] bounded (scalarDet (embeddedMatrix F G m) m) U V)
    (pay : Γ ⊢[PRAAx] le (D+E*unit p) (((m*S)*err)*unit p))
    (read : Γ ⊢[PRAAx]
      upper (fstT (sample p (normHeightNumerator T C S m U) (normHeightDenominator T C S m V)))
        (normalize (ZT.ofNat (m*S)*completionHeightDifference N level ell r v H loss vp vm gp gm idx) D)
        E D) :
    Γ ⊢[PRAAx] heightBudget N level ell r v H loss vp vm gp gm idx err :=
  height_budget_of_single_root_cap F G T W C S m U V one p D N level ell r v H loss vp vm gp gm idx E err
    hm hs hv hD rank coverage places
    (cap_of_determinant_bound (embeddedMatrix F G m) m U V (query (embeddedMatrix F G m) m U V one)
      hm hv detBound) pay read

/-! ## Added in the check of the report: the consumer's arguments

`ScalarElevenProducer.scalar11_of_completion_ceiling` derives `ScalarElevenCofinal.scalarAtCutoff11`
(the hypothesis `scalar` of the continuation, `T ≤ W + 11·U` at the cutoff coordinate) from the
selected family, the bookkeeping and the nine hypotheses of the completion ceiling; two of those are
schemas with a quantifier over a precision (`archimedeanRootCap`, a bound on every root product, and
`finitePlaceBudget`, an order between named reals). The two theorems below substitute
`height_budget_of_determinant_bound` at the arguments of the cofinal consumer instead:

* `long_height_budget_of_determinant_bound`: `TerminalJoinNearBound.longHeightBudget` from the full
  rank, the denominator coverage, the prime certificates, the determinant bound `|det| ≤ U/V`, the
  payment `D + E·2^p ≤ deg·S·el·2^p` and one reading of the logarithm of
  `U^S·numCaps / (V^S·denCaps)` at precision `p`;
* `scalar11_of_determinant_bound`: `scalarAtCutoff11 s t M` from the public guards, `1 ≤ r ≤ dim`,
  the rank fraction, the translate count, the reserve, the level allowance and the hypotheses above,
  at the halves of the short exponent.

Among the hypotheses on the long completion (`fullRank` to `read`), only `primeCertificates` is not an
equation or an order between terms: it is a statement about every prime below the cutoff `C`. The
precision-indexed schemas of the ceiling route do not occur. Every hypothesis is open: the
terms `F G T W C S deg U V p D E` are arbitrary, and nothing identifies them with the completion of
the selected family. -/

section Consumer

open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open NearRowsCofinal (cutoffCoordinate)
open TerminalJoinNearBound (farCutoff base charge rankFraction translateCount roundingReserve
  levelAllowance shortPosHalf shortNegHalf longHeightBudget near_scalar_at_short_halves)
open TerminalJoinCeiling (scalarFullRank denominatorCoverage)
open ScalarElevenCofinal (scalarAtCutoff11)
open ScalarElevenProducer (scalar11_of_main)

variable {Δ : List (Fm PTm 1)}

/-- The long-side height budget at the consumer's arguments from the norm product formula with one
exact determinant bound and one logarithm reading. -/
theorem long_height_budget_of_determinant_bound (s : Inputs)
    (n t M levelNumerator r dim height vp vm gp gm translates dimR el : PTm 1)
    (F G T W C S deg U V p D E : PTm 1)
    (hdeg : Δ ⊢[PRAAx] le one deg) (hS : Δ ⊢[PRAAx] le one S)
    (hV : Δ ⊢[PRAAx] le one V) (hD : Δ ⊢[PRAAx] le one D)
    (fullRank : Δ ⊢[PRAAx] scalarFullRank F G deg)
    (coverage : Δ ⊢[PRAAx] denominatorCoverage F G C S deg)
    (places : Δ ⊢[PRAAx] primeCertificates F G T W C S deg)
    (detBound : Δ ⊢[PRAAx] bounded (scalarDet (embeddedMatrix F G deg) deg) U V)
    (pay : Δ ⊢[PRAAx] le (D+E*unit p) (((deg*S)*el)*unit p))
    (read : Δ ⊢[PRAAx]
      upper (fstT (sample p (normHeightNumerator T C S deg U) (normHeightDenominator T C S deg V)))
        (normalize (ZT.ofNat (deg*S)*completionHeightDifference (farCutoff s n t) (base s n t)
          levelNumerator r dim height (TerminalJoinNearBound.loss s n t M) vp vm gp gm
          (charge s n t M translates dimR)) D)
        E D) :
    Δ ⊢[PRAAx] longHeightBudget s n t M levelNumerator r dim height vp vm gp gm translates dimR el :=
  height_budget_of_determinant_bound F G T W C S deg U V p D (farCutoff s n t) (base s n t)
    levelNumerator r dim height (TerminalJoinNearBound.loss s n t M) vp vm gp gm
    (charge s n t M translates dimR) E el
    hdeg hS hV hD fullRank coverage places detBound pay read

/-- **`scalarAtCutoff11` from one determinant bound and one logarithm reading** at the cutoff
coordinate and at the halves of the short exponent. -/
theorem scalar11_of_determinant_bound (s : Inputs)
    (t M r dim height gp gm eu el levelNumerator translates dimR : PTm 1)
    (F G T W C S deg U V p D E : PTm 1)
    (srcF : Δ ⊢[PRAAx] PrimeRemainderCenterName.source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] PrimeRemainderCenterName.source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Δ ⊢[PRAAx] le one M)
    (hr : Δ ⊢[PRAAx] le one r) (hrv : Δ ⊢[PRAAx] le r dim)
    (rank : Δ ⊢[PRAAx] rankFraction s cutoffCoordinate t r dim)
    (count : Δ ⊢[PRAAx] translateCount s cutoffCoordinate t M translates dimR dim)
    (reserve : Δ ⊢[PRAAx] roundingReserve s cutoffCoordinate t M r eu el)
    (levelPay : Δ ⊢[PRAAx] levelAllowance s cutoffCoordinate t M levelNumerator)
    (hdeg : Δ ⊢[PRAAx] le one deg) (hS : Δ ⊢[PRAAx] le one S)
    (hV : Δ ⊢[PRAAx] le one V) (hD : Δ ⊢[PRAAx] le one D)
    (fullRank : Δ ⊢[PRAAx] scalarFullRank F G deg)
    (coverage : Δ ⊢[PRAAx] denominatorCoverage F G C S deg)
    (places : Δ ⊢[PRAAx] primeCertificates F G T W C S deg)
    (detBound : Δ ⊢[PRAAx] bounded (scalarDet (embeddedMatrix F G deg) deg) U V)
    (pay : Δ ⊢[PRAAx] le (D+E*unit p) (((deg*S)*el)*unit p))
    (read : Δ ⊢[PRAAx]
      upper (fstT (sample p (normHeightNumerator T C S deg U) (normHeightDenominator T C S deg V)))
        (normalize (ZT.ofNat (deg*S)*completionHeightDifference (farCutoff s cutoffCoordinate t)
          (base s cutoffCoordinate t) levelNumerator r dim height
          (TerminalJoinNearBound.loss s cutoffCoordinate t M)
          (shortPosHalf s cutoffCoordinate t M r height gp eu) (shortNegHalf s cutoffCoordinate t M r gm)
          gp gm (charge s cutoffCoordinate t M translates dimR)) D)
        E D) :
    Δ ⊢[PRAAx] scalarAtCutoff11 s t M :=
  scalar11_of_main s t M
    (near_scalar_at_short_halves s cutoffCoordinate t M r dim height gp gm eu el levelNumerator
      translates dimR srcF srcG large hM hr hrv rank count reserve levelPay
      (long_height_budget_of_determinant_bound s cutoffCoordinate t M levelNumerator r dim height
        (shortPosHalf s cutoffCoordinate t M r height gp eu) (shortNegHalf s cutoffCoordinate t M r gm)
        gp gm translates dimR el F G T W C S deg U V p D E hdeg hS hV hD fullRank coverage places
        detBound pay read))

end Consumer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap

#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.cap_of_determinant_bound
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.norm_power_bound_of_determinant_bound
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.height_budget_of_determinant_bound

#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.determinant_with_slack
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.determinant_bound_of_single_cap
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.single_query_closed
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.cleared_bound
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.norm_power_bound_of_single_cap
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.norm_height_of_single_cap
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.height_budget_of_single_root_cap
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.long_height_budget_of_determinant_bound
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenRootCap.scalar11_of_determinant_bound
