import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsRunning
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderEnvelope

/-! Exact addition of a coded list of logarithmic prices. At observation
precision p use the comparison at scale 2^p. Then the total rounding
error is bounded by (m+1)/2^p. The envelope theorem removes this error. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_regular constant_at)
open GaussianNamedPositiveExponentialOrder (real_order_at)
open GaussianNamedRealOrderEnvelope (order_from_envelope)
open GaussianPositiveRationalLogarithm (logF source name_regular subst_source subst_data)
open RationalGaussianEmbedding (embed subst_embed)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalMonicSplitPlaceComparison (diagonal nonzeroEntries)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalValueBounds (upper upper_congr upper_two_errors_same upper_triangle_same)
open TerminalRateCeiling (under)
open private reader cap_step from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsFinite

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "data" => GaussianPositiveRationalLogarithm.data

private theorem positive (r : ZB) (U V y D m : PTm n)
    (hr : Γ ⊢[PRAAx] factorPrices r U V y D m) :
    Γ ⊢[PRAAx] source (capProduct U m) (capProduct V m) := by
  ipra_induct_upto m (⟨le_QF _ _,le_QF _ _⟩) using [subst_capProduct,subst_source]
  · exact .andI (le_congr (.eqRefl _) (prod_zero reader U).eqSymm (le_refl one))
      (le_congr (.eqRefl _) (prod_zero reader V).eqSymm (le_refl one))
  · ipra_step [ih,hi] using [subst_capProduct,subst_source]
    have e := (hr.allOpen.wk.wk.impE hi).andE₁
    exact .andI (le_congr (.eqRefl _) (cap_step _ _).eqSymm
        (Common.one_le_mul _ _ ih.andE₁ e.andE₁))
      (le_congr (.eqRefl _) (cap_step _ _).eqSymm
        (Common.one_le_mul _ _ ih.andE₂ e.andE₂))

private theorem observe_constant (a : ZT n) (D p : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] fstT (ap2 constantF p (embed (normalize a D))) ≐ normalize a D :=
  (congrFst (constant_at _ _)).eqTrans
    ((fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ hd)))

private theorem overshoot (a : ZT n) (D K m : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] upper (normalize (ZT.ofNat K*a+ZT.ofNat m+ZT.ofNat one) (K*D))
      (normalize a D) (succ m) K := by
  have h := Common.one_le_mul _ _ hk hd
  apply RationalRepresentedUpper.from_signed _ _ _ _ _ _ _ _ h hd
    (normalize_preserves_value _ _ h) (normalize_preserves_value _ _ hd)
  unfold RationalRepresentedUpper.left RationalRepresentedUpper.right
  ipra_zle 𝔞 (succ m*K*D)*sl hd

private theorem sample (r : ZB) (U V y D m p : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] factorPrices r U V y D m) :
    Γ ⊢[PRAAx] upper (fstT (ap2 logF p (data (capProduct U m) (capProduct V m))))
      (fstT (ap2 constantF p (embed (normalize (r.sum m y) D)))) (two+succ m) (unit p) := by
  have hk := unit_positive (Γ := Γ) p
  have h := Common.one_le_mul _ _ hk hd
  have cmp := priced_of_factors r U V y D (unit p) m hd hk hr
  have rate := TerminalRateReading.rate_order _ _ _ (prefixPrice r y (unit p) m) h
    (positive _ _ _ _ _ _ hr) (le_congr (.eqRefl _) (mul_comm _ _) cmp)
  have left := upper_two_errors_same hk (real_order_at _ _ _ _ p p rate)
  have step := overshoot (r.sum m y) D (unit p) m hd hk
  exact upper_triangle_same hk left (upper_congr (observe_constant _ _ p h).eqSymm
    (observe_constant _ _ p hd).eqSymm (.eqRefl _) (.eqRefl _) step)

theorem under_of_factors (r : ZB) (U V y D m : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] factorPrices r U V y D m) :
    Γ ⊢[PRAAx] under (capProduct U m) (capProduct V m) D (r.sum m y) := by
  have s := positive _ _ _ _ _ _ hr
  refine .andI s (order_from_envelope _ _ _ _ (two+succ m)
    (name_regular _ _ s) (constant_regular _) ?_)
  ipra_enter with [hd,hr] using [subst_data,subst_capProduct,subst_embed,subst_normalize,
    subst_factorPrices,ZT.subst,ZB.sum]
  exact sample _ _ _ _ _ _ _ hd hr

variable {Δ : List (Fm PTm 1)}

theorem log_of_factor_prices (r : ZB) (S U V y m k D : PTm 1)
    (hd : Δ ⊢[PRAAx] le one D) (hs : Δ ⊢[PRAAx] nonzeroEntries S m)
    (caps : Δ ⊢[PRAAx] factorCaps S U V m) (hr : Δ ⊢[PRAAx] factorPrices r U V y D m) :
    Δ ⊢[PRAAx] logBound (determinant (diagonal S m) m) k D (ZT.ofNat k*r.sum m y) :=
  log_of_diagonal _ _ _ _ _ _ _ hd hs caps (under_of_factors _ _ _ _ _ _ hd hr)

#print axioms under_of_factors
#print axioms log_of_factor_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
