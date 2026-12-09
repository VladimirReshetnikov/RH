import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryAffine
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion
import IPRADerivations.Analysis.Exponential.Estimates.Lipschitz.GaussianRationalUniformExponentialLipschitz
import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialRationalRadiusTail

/-!
# The exponential germ of the anchor factor

The continued transform carries the anchor factor `A^s = 2^{r s}`; in the chart of the stage `t`,
`s = σ_t - (u/v)·z`, so `A^s = A^{σ_t}·exp(κ z)` with `κ = -(u/v)·r·ln 2`. In the calculus `ln 2`
is replaced by a rational `ℓ`, and the rate is the Gaussian rational

  `κ = anchorRate u v r ℓ = -((u·r)/v)·ℓ`.

The germ of `exp(κ z)` is the coefficient table of the truncated exponential series

  `anchorGerm κ K (z) = ∑_{j ≤ K} (κ z)^j / j!`              (`anchor_evaluation`),

the dilation by `κ` of the table `expTable K` with coefficients `1/j!` (stored highest degree
first). Proved here, as object derivations for free terms:

* `anchor_length`, `anchor_canonical`: length `K+1` and canonical coefficients in the format of the
  continuation (`PrimeRemainderLaplaceCauchyDiskCaps.canonicalCoefficients`), with no hypothesis;
* `exponential_cap`, `anchor_disk_cap`: if `|κ| ≤ U/V` and `U·ρ ≤ R·V·S`, then on the disk
  `|z| ≤ ρ/S` the germ is at most `3^R` (the rational program bounding `e^{|κ|ρ/S}`), uniformly in
  the degree `K`;
* `anchor_truncation`: the tail of the series. If `|κ z| ≤ A/B` and `2A ≤ B·(K+2)`, then for every
  `k`, `|anchorGerm κ (K+k) (z) - anchorGerm κ K (z)| ≤ 2·A^{K+1} / (B^{K+1}·(K+1)!)`;
* `germ_lipschitz`, `rate_distance`, `anchor_rate_error`: the error from the rational `ℓ`. Two
  rationals `ℓ`, `ℓ'` with `|ℓ - ℓ'| ≤ δ/δ'` give, on `|z| ≤ ρ/S` and with `|κ z|, |κ' z| ≤ R`,
  `|anchorGerm κ K (z) - anchorGerm κ' K (z)| ≤ 3^R·(u r δ ρ)/(v δ' S)`;
* `centredGerm c κ K (z) = ∑_{j ≤ K} (c + κz)^j/j!` (`centred_evaluation`), the germ carrying the
  constant `A^{σ_t} ≈ e^c` inside its argument, and `centred_overlap`: if the next centre is
  `c' = c + κ/2` exactly, the change of centre `FinitePolePilotTransfer.chartOverlap` holds at every
  error.

Not proved here: no mathematical input is assumed. The positivity of denominators, the bounds of
`κ`, `κz`, `z`, `ℓ - ℓ'` and the displayed order relations are hypotheses (named arguments of each
theorem). In particular nothing here compares `ℓ` with `ln 2` itself: the dependence on `ℓ` is the
explicit Lipschitz bound between two rational choices.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorGermTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qadd qmul qmul_canonical positive_product subst_qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub subst_bounded subst_qnegative)
open GaussianRationalPolynomialDilation (dilated dilated_length dilated_lookup dilation_evaluation
  subst_dilated)
open GaussianRationalPolynomialExponential (inverseFactorial subst_inverseFactorial scalarBody scalarSum
  scalar_body_at factorial_positive)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_negative)
open GaussianRationalSyntheticDivision (qmul_congr)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients)
open ChartDictionaryAffine (chartTable chart_length chart_evaluation chart_canonical chart_overlap_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The exponential table -/

/-- The entry `1/(K-i)!` at the position `i` (`var 1 = K`). -/
def expBody : PTm 2 := inverseFactorial (monus (var 1) (var 0))

/-- The coefficient table of `∑_{j ≤ K} w^j/j!`, highest degree first. -/
def expTable (K : PTm n) : PTm n := sequence expBody (succ K) K
ipra_subst expTable

theorem exp_body_at (K i : PTm n) : inst2 expBody i K = inverseFactorial (monus K i) := by
  simp [expBody,inst2]

theorem exp_length (K : PTm n) : Γ ⊢[PRAAx] length (expTable K) ≐ succ K := sequence_length _ _ _

theorem exp_entry (K i : PTm n) (hi : Γ ⊢[PRAAx] le i K) :
    Γ ⊢[PRAAx] entry (expTable K) i ≐ inverseFactorial (monus K i) := by
  have h := sequence_decode (Γ := Γ) expBody (x := K) ((succ_monus_succ _ _).eqTrans hi)
  rw [exp_body_at] at h
  exact h

/-- The coefficient of degree `j ≤ K` is `1/j!`. -/
theorem exp_coefficient (K j : PTm n) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] coefficient (expTable K) K j ≐ inverseFactorial j := by
  have c := GaussianRationalMonicReconstruction.complement K j hj
  have e : Γ ⊢[PRAAx] inverseFactorial (monus K (monus K j)) ≐ inverseFactorial j := by
    ipra_congr (inverseFactorial (var 0) : PTm 1) with [c]
  exact (exp_entry K (monus K j) (Common.monus_le_self K j)).eqTrans e

/-- `expTable K (w) = ∑_{j ≤ K} w^j/j!`. -/
theorem exp_evaluation (K w : PTm n) : Γ ⊢[PRAAx] evaluate (expTable K) w ≐ scalarSum w K := by
  refine (evaluate_power_sum (expTable K) K w (exp_length K)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded termBody scalarBody (succ K)
    (GaussianRationalPowerExpansion.data (expTable K) K w) w (.allI (.impI ?_))
  let Δ := lt (var 0) (succ (Syn.shift K)) :: Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] le (var 0) (Syn.shift K) := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0
  have e : Δ ⊢[PRAAx] inst2 termBody (var 0) (GaussianRationalPowerExpansion.data (expTable (Syn.shift K))
      (Syn.shift K) (Syn.shift w)) ≐ qmul (inverseFactorial (var 0)) (GaussianRationalReciprocal.power (Syn.shift w) (var 0)) :=
    (term_body_at _ _ _ _).eqTrans (qmul_congr (exp_coefficient _ _ h) (.eqRefl _))
  simpa only [Δ,Syn.shift,subst_expTable,GaussianRationalPowerExpansion.subst_data,scalar_body_at,
    ConciseIPRA.PTm.subst_succ] using e

/-! ### The anchor germ -/

/-- The germ of `exp(κ z)`: `z ↦ ∑_{j ≤ K} (κz)^j/j!`. -/
def anchorGerm (κ K : PTm n) : PTm n := dilated (expTable K) K κ
ipra_subst anchorGerm [subst_dilated,subst_expTable]

theorem anchor_length (κ K : PTm n) : Γ ⊢[PRAAx] length (anchorGerm κ K) ≐ succ K := dilated_length _ _ _

/-- `anchorGerm κ K (z) = ∑_{j ≤ K} (κz)^j/j!`. -/
theorem anchor_evaluation (κ K z : PTm n) :
    Γ ⊢[PRAAx] evaluate (anchorGerm κ K) z ≐ scalarSum (qmul κ z) K :=
  (dilation_evaluation (expTable K) K κ z (exp_length K)).eqTrans (exp_evaluation K _)

/-- The coefficients of the anchor germ are canonical, in the format of the continuation. -/
theorem anchor_canonical (κ K J : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (anchorGerm κ K) K J := by
  unfold canonicalCoefficients
  ipra_enter [_hin] using [subst_anchorGerm]
  exact GaussianRationalHorner.canonical_congr (dilated_lookup _ _ _ _ (Common.monus_le_self _ _))
    (qmul_canonical _ _)

/-! ### The cap -/

/-- `|∑_{j ≤ K} q^j/j!| ≤ 3^R` for `|q| ≤ R`, uniformly in `K`. -/
theorem exponential_cap (q R K : PTm n) (hq : Γ ⊢[PRAAx] bounded q R one) :
    Γ ⊢[PRAAx] bounded (scalarSum q K) (pw (num 3) R) one :=
  bounded_radius_mono _ _ _ _ _ (factorial_positive _) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _)
      (GaussianRationalUniformExponentialLipschitz.numerator_upper R K))
    (GaussianExponentialDiskMajorant.disk_majorant q R K hq)

private theorem cap_point (κ K ρ S U V R z : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hκ : Γ ⊢[PRAAx] bounded κ U V) (reach : Γ ⊢[PRAAx] le (U*ρ) (R*(V*S)))
    (hz : Γ ⊢[PRAAx] bounded z ρ S) :
    Γ ⊢[PRAAx] bounded (evaluate (anchorGerm κ K) z) (pw (num 3) R) one := by
  have kz : Γ ⊢[PRAAx] bounded (qmul κ z) R one :=
    bounded_radius_mono _ _ _ _ _ (positive_product V S hV hS) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) reach) (bounded_product κ z U V ρ S hV hS hκ hz)
  exact bound_congr (anchor_evaluation κ K z).eqSymm (.eqRefl _) (.eqRefl _) (exponential_cap _ R K kz)

/-- **Cap.** If `|κ| ≤ U/V` and `U·ρ ≤ R·V·S`, the anchor germ is at most `3^R` on `|z| ≤ ρ/S`. -/
theorem anchor_disk_cap (κ K ρ S U V R : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hκ : Γ ⊢[PRAAx] bounded κ U V) (reach : Γ ⊢[PRAAx] le (U*ρ) (R*(V*S))) :
    Γ ⊢[PRAAx] diskCap (anchorGerm κ K) ρ S (pw (num 3) R) one := by
  unfold diskCap
  ipra_enter [hz] with [hS,hV,hκ,reach] using [subst_anchorGerm,subst_bounded]
  exact cap_point _ _ _ _ _ _ _ (var 0) hS hV hκ reach hz

/-! ### The truncation tail -/

/-- **Truncation tail.** If `|κz| ≤ A/B` and `2A ≤ B·(K+2)`, every longer germ `K+k` differs from
the germ of degree `K` at `z` by at most `2·A^{K+1}/(B^{K+1}·(K+1)!)`. -/
theorem anchor_truncation (κ K k z A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] bounded (qmul κ z) A B) (h : Γ ⊢[PRAAx] le (two*A) (B*succ (succ K))) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (anchorGerm κ (K+k)) z) (evaluate (anchorGerm κ K) z)
      (two*pw A (succ K)) (pw B (succ K)*Products.fact (succ K)) := by
  have far : Γ ⊢[PRAAx] GaussianRationalExponentialTail.scalarPrefix (qmul κ z) (succ K+k) ≐
      evaluate (anchorGerm κ (K+k)) z :=
    (GaussianRationalFiniteSum.sum_index_congr scalarBody (by ipra_ring) (.eqRefl _)).eqTrans
      (anchor_evaluation κ (K+k) z).eqSymm
  have near : Γ ⊢[PRAAx] GaussianRationalExponentialTail.scalarPrefix (qmul κ z) (succ K) ≐
      evaluate (anchorGerm κ K) z := (anchor_evaluation κ K z).eqSymm
  exact distance_congr far near (.eqRefl _) (.eqRefl _)
    (GaussianExponentialRationalRadiusTail.finite_remainder (qmul κ z) A B (succ K) k hB hq h)

/-! ### The error from the rational logarithm -/

/-- The rate `κ = -((u·r)/v)·ℓ` of the anchor factor, with `ℓ` a rational approximation of
`ln 2`. -/
def anchorRate (u v r ℓ : PTm n) : PTm n := qnegative (qmul (radiusPoint (u*r) v) ℓ)
ipra_subst anchorRate [subst_qnegative,subst_qmul,subst_radiusPoint]

/-- **Lipschitz in the rate.** With `|κz|, |κ'z| ≤ R` and `|κz - κ'z| ≤ A/B`, the two germs differ
at `z` by at most `3^R·A/B`. -/
theorem germ_lipschitz (κ κ' K z R A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hu : Γ ⊢[PRAAx] bounded (qmul κ z) R one) (hv : Γ ⊢[PRAAx] bounded (qmul κ' z) R one)
    (hd : Γ ⊢[PRAAx] distanceBounded (qmul κ z) (qmul κ' z) A B) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (anchorGerm κ K) z) (evaluate (anchorGerm κ' K) z)
      (pw (num 3) R*A) B :=
  distance_congr (anchor_evaluation κ K z).eqSymm (anchor_evaluation κ' K z).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalUniformExponentialLipschitz.scalar_sum_lipschitz _ _ R A B K hB hu hv hd)

/-- Two rationals `ℓ`, `ℓ'` with `|ℓ - ℓ'| ≤ δ/δ'` give `|κz - κ'z| ≤ (u r δ ρ)/(v δ' S)` on
`|z| ≤ ρ/S`. -/
theorem rate_distance (u v r ℓ ℓ' z δ δ' ρ S : PTm n) (hv : Γ ⊢[PRAAx] le one v)
    (hδ : Γ ⊢[PRAAx] le one δ') (hS : Γ ⊢[PRAAx] le one S)
    (hℓ : Γ ⊢[PRAAx] distanceBounded ℓ ℓ' δ δ') (hz : Γ ⊢[PRAAx] bounded z ρ S) :
    Γ ⊢[PRAAx] distanceBounded (qmul (anchorRate u v r ℓ) z) (qmul (anchorRate u v r ℓ') z)
      ((u*r)*(δ*ρ)) (v*(δ'*S)) := by
  have split : Γ ⊢[PRAAx] qsub (qmul (anchorRate u v r ℓ) z) (qmul (anchorRate u v r ℓ') z) ≐
      qnegative (qmul (radiusPoint (u*r) v) (qmul (qsub ℓ ℓ') z)) := by
    unfold anchorRate
    ipra_gauss_eq
  have inner := bounded_product (qsub ℓ ℓ') z δ δ' ρ S hδ hS hℓ hz
  have outer := bounded_product _ _ _ _ _ _ hv (positive_product _ _ hδ hS) (radius_bounded (u*r) v hv) inner
  exact bound_congr split.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_negative _ _ _ (positive_product _ _ hv (positive_product _ _ hδ hS)) outer)

/-- **The error from `ℓ`.** For two rational logarithms `ℓ`, `ℓ'` with `|ℓ - ℓ'| ≤ δ/δ'`, on
`|z| ≤ ρ/S` and with `|κz|, |κ'z| ≤ R`, the anchor germs differ by at most `3^R (u r δ ρ)/(v δ' S)`. -/
theorem anchor_rate_error (u v r ℓ ℓ' K z δ δ' ρ S R : PTm n) (hv : Γ ⊢[PRAAx] le one v)
    (hδ : Γ ⊢[PRAAx] le one δ') (hS : Γ ⊢[PRAAx] le one S)
    (hℓ : Γ ⊢[PRAAx] distanceBounded ℓ ℓ' δ δ') (hz : Γ ⊢[PRAAx] bounded z ρ S)
    (hu : Γ ⊢[PRAAx] bounded (qmul (anchorRate u v r ℓ) z) R one)
    (hu' : Γ ⊢[PRAAx] bounded (qmul (anchorRate u v r ℓ') z) R one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (anchorGerm (anchorRate u v r ℓ) K) z)
      (evaluate (anchorGerm (anchorRate u v r ℓ') K) z) (pw (num 3) R*((u*r)*(δ*ρ))) (v*(δ'*S)) :=
  germ_lipschitz _ _ K z R _ _ (positive_product _ _ hv (positive_product _ _ hδ hS)) hu hu'
    (rate_distance u v r ℓ ℓ' z δ δ' ρ S hv hδ hS hℓ hz)

/-! ### The centred germ -/

/-- The germ `z ↦ ∑_{j ≤ K} (c + κz)^j/j!` of `exp(c + κz)`. -/
def centredGerm (c κ K : PTm n) : PTm n := chartTable (expTable K) K c κ

theorem centred_length (c κ K : PTm n) : Γ ⊢[PRAAx] length (centredGerm c κ K) ≐ succ K := chart_length _ _ _ _

theorem centred_evaluation (c κ K z : PTm n) :
    Γ ⊢[PRAAx] evaluate (centredGerm c κ K) z ≐ scalarSum (qadd c (qmul κ z)) K :=
  (chart_evaluation _ K c κ z (exp_length K)).eqTrans (exp_evaluation K _)

theorem centred_canonical (c κ K J : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (centredGerm c κ K) K J :=
  chart_canonical _ K c κ K J (.eqRefl _)

/-- **Exact overlap of the centred germs.** If the next centre is `c' = c + κ/2`, the centred
germs at `c'` and `c` satisfy the change of centre at every error. -/
theorem centred_overlap (c' c κ K U V R S e : PTm n)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul κ LogDerivGermOverlap.half) ≐ c')
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hκ : Γ ⊢[PRAAx] bounded κ U V) (reach : Γ ⊢[PRAAx] le (U*num 10*S) (R*(V*num 16))) :
    Γ ⊢[PRAAx] chartOverlap (centredGerm c' κ K) (centredGerm c κ K) e :=
  chart_overlap_self (expTable K) K c' c κ U V R S e (exp_length K) hstep hS hV hκ reach

#print axioms exp_evaluation
#print axioms anchor_evaluation
#print axioms anchor_canonical
#print axioms anchor_disk_cap
#print axioms anchor_truncation
#print axioms anchor_rate_error
#print axioms centred_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorGermTable
