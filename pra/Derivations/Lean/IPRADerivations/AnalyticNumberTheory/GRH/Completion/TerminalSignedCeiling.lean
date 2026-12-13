import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSignedProducer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinPayments

/-!
# The product formula of a norm in the signed height interface

Two interfaces lead from a nonzero scalar to the long height budget of the scalar comparison.

* `TerminalJoinCeiling` works with the norm of a scalar `G` in the monic algebra of `F`. Its finite
  places are given by `primeCertificates`: at every prime below the cutoff, two matrices with
  integral inverses that bring the multiplication matrix to a local normal form. Its archimedean
  place is given by `archimedeanRootCap` at the ceiling of an exponential, and its budget by
  `finitePlaceBudget`, a comparison of the named logarithm of the finite cap product with a rational.
* `TerminalSignedHeight` works with any nonzero rational `x`. Its finite places are given by
  `signedBounds`: a signed upper bound for the valuation of `x` at every prime below the cutoff. Its
  archimedean place is `archimedean`, and its budget is `reading`, one sampled comparison.

The certificates of the first interface are used only to derive the valuation bounds of the second.
This module moves the other two inputs across, so that the norm can be used with valuation bounds
and no certificate.

* `nonzero_of_rank`: full rank of the multiplication matrix gives a nonzero norm.
* `archimedean_of_roots`: the root product bound is the archimedean bound of the norm.
* `reading_of_ceiling`: the ceiling payment and the comparison of the named logarithm of the finite
  cap product give the sampled reading at the ceiling, with reading error one at the clock of
  `TerminalSignedHeight`. The positivity of the cap products is `TerminalCapsPositive.caps_positive`.
* `scalar11_of_signed_ceiling`: the witness `scalarAtCutoff11` from the guards, the data of one
  greedy sequence, `1 ≤ deg, S, Dc`, full rank, the valuation bounds `signedBounds` for the norm, the
  root cap and the budget. The rank, the translate count, the level and the rounding allowances are
  those of `TerminalSignedProducer.scalar_short`; the allowance for the ceiling is
  `TerminalJoinPayments.ceilingAllowance`.

Not proved: the greedy data, full rank, the valuation bounds, the root cap and the budget.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedCeiling

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (powerCaps numeratorProduct denominatorProduct signedBounds)
open GaussianCharacteristicDeterminantProduct (rootProductBounds)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameEquivalence (cross_refl)
open GaussianNamedExponentialCeiling (ceilingNumerator ceilingDenominator)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianPositiveRationalLogarithm (source logF)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open RationalMonicScalarNorm (norm multiplicationMatrix embeddedMatrix norm_nonzero_of_full_rank)
open RationalPrimeValuation (nonzero)
open RationalValueBounds (upper_congr upper_mono upper_two_errors_same)
open TerminalCompletionCeilingHeight (archimedeanCharge)
open TerminalCompletionCeilingLogarithm
  (capRadius ceilingLogCost paid_completion_archimedean_logarithm rational_logarithm_power_order)
open TerminalCompletionExponential (completionExponent)
open TerminalCompletionHeightLogarithm (completion_height_logarithm_split)
open TerminalSignedHeight (support clock archimedean reading)
open private original_logarithm_charge_sum from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionCeilingHeight

local notation "logData" => GaussianPositiveRationalLogarithm.data

section General

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator of the rational ceiling of the exponential of the completion exponent. -/
def capNum (D k r pCap : PTm n) (a e : ZT n) : PTm n :=
  ceilingNumerator constantF (capRadius D (completionExponent k r a e))
    (embed (normalize (completionExponent k r a e) D)) pCap

/-- Its denominator. -/
def capDen (D k r pCap : PTm n) (a e : ZT n) : PTm n :=
  ceilingDenominator constantF (capRadius D (completionExponent k r a e))
    (embed (normalize (completionExponent k r a e) D)) pCap

/-- A root product bound is the archimedean bound of the norm. -/
theorem archimedean_of_roots (F G m S U V K : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (roots : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F G m) m U V K) :
    Γ ⊢[PRAAx] archimedean (norm F G m) S U V :=
  RationalMonicArchimedeanBound.norm_power_bound F G m S U V K hm hv roots

/-- Full rank of the multiplication matrix gives a nonzero norm. -/
theorem nonzero_of_rank (F G m : PTm n)
    (rank : Γ ⊢[PRAAx] GaussianRationalRankNullityCriterion.rank (embeddedMatrix F G m) m m ≐ m) :
    Γ ⊢[PRAAx] nonzero (norm F G m) :=
  RationalDeterminantPrimeProduct.determinant_numerator_positive (multiplicationMatrix F G m) m
    (norm_nonzero_of_full_rank F G m rank)

/-- **The sampled reading at the exponential ceiling.** The ceiling payment and the comparison of
the named logarithm of the finite cap product with the signed budget, less the archimedean charge,
give the reading of `TerminalSignedHeight` at the ceiling, and the denominator of the ceiling is
positive. -/
theorem reading_of_ceiling (T C S m D k r pCap capError extra : PTm n) (a e Δ : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (paid : Γ ⊢[PRAAx] le (ceilingLogCost D (completionExponent k r a e)*D) (capError*unit pCap))
    (budget : Γ ⊢[PRAAx] realOrder logF constantF
      (logData (numeratorProduct (powerCaps T C m) C) (denominatorProduct (powerCaps T C m) C))
      (embed (normalize (ZT.ofNat (m*S)*Δ-archimedeanCharge m S capError (completionExponent k r a e))
        D))) :
    let U := pw (capNum D k r pCap a e) m
    let V := pw (capDen D k r pCap a e) m
    Γ ⊢[PRAAx] le one V ⋏ reading T C S m U V D extra Δ := by
  intro U V
  let A := completionExponent k r a e
  let q := normalize (ZT.ofNat (m*S)*Δ) D
  let p := clock D extra
  have oneCap := paid_completion_archimedean_logarithm k r m D capError pCap a e hD paid
  have rootCap : Γ ⊢[PRAAx] source U V :=
    GaussianHarmonicLogarithmPower.power_source _ _ m oneCap.andE₁
  have powerCap : Γ ⊢[PRAAx] source (pw U S) (pw V S) :=
    GaussianHarmonicLogarithmPower.power_source U V S rootCap
  have arch := rational_logarithm_power_order U V S D (ZT.ofNat m*(A+ZT.ofNat capError)) hD rootCap
    oneCap.andE₂
  have finite := TerminalCapsPositive.caps_positive (Γ := Γ) T C m
  have total := original_logarithm_charge_sum _ _ _ _ D (archimedeanCharge m S capError A)
    (ZT.ofNat (m*S)*Δ) hD powerCap finite arch budget
  have bound := GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (completion_height_logarithm_split T C S m U V powerCap finite)
    (cross_refl _ _ (constant_regular (embed q))) total
  have read := (congrFst (constant_at (Γ := Γ) p (embed q))).eqTrans
    ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point q
      (RationalNormalForm.normalize_well_formed _ _ hD)))
  have sampled := upper_two_errors_same (unit_positive p)
    (upper_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) (real_order_at _ _ _ _ p p bound))
  have digits : Γ ⊢[PRAAx] le (two*D) (one*unit p) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (TerminalSignedHeight.paid m S D extra two hm hs (le_refl two)).andE₁
  exact .andI rootCap.andE₂ (upper_mono _ _ _ _ _ _ (unit_positive p) sampled digits)

end General

open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open SpreadGreedyScalar (rank translates data)
open TerminalAmountReserve (error)
open TerminalJoinCeiling (scalarFullRank archimedeanRootCap)
open TerminalJoinNearBound (shortPosHalf shortNegHalf)
open TerminalJoinPayments (ceilingAllowance ceiling_paid)
open TerminalSignedProducer (difference)

variable {Γ : List (Fm PTm 1)}

/-- **The witness `scalarAtCutoff11` from the norm with valuation bounds.** The scalar is `G` in the
monic algebra of `F`. Its finite places enter through `signedBounds` for the norm, at the support of
the `S`-th power of the norm extended by `C₀`; no place certificate is used. -/
theorem scalar11_of_signed_ceiling (s : Inputs) (t M : PTm 1) (q R P : PTm 2)
    (dim d dimR f Z A B y height gp gm : PTm 1)
    (F G T C₀ S deg K Dc k pCap extra : PTm 1) (a e : ZT 1)
    (srcF : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (obs : Γ ⊢[PRAAx] data s cutoffCoordinate t M q R P dim d dimR f Z A B y)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hS : Γ ⊢[PRAAx] le one S) (hDc : Γ ⊢[PRAAx] le one Dc)
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg) :
    let n := cutoffCoordinate
    let r := rank s n t M q R dim dimR y
    let x := norm F G deg
    let C := support x S C₀
    let capError := ceilingAllowance Dc k r pCap a e
    let vp := shortPosHalf s n t M r height gp (error s n t M r)
    let vm := shortNegHalf s n t M r gm
    (Γ ⊢[PRAAx] signedBounds T C x S deg) →
    (Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e) →
    (Γ ⊢[PRAAx] realOrder logF constantF
      (logData (numeratorProduct (powerCaps T C deg) C) (denominatorProduct (powerCaps T C deg) C))
      (embed (normalize (ZT.ofNat (deg*S)*
          difference s n t M r dim height vp vm gp gm (translates s n t M dim dimR) dimR-
        archimedeanCharge deg S capError (completionExponent k r a e)) Dc))) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t M) := by
  intro n r x C capError vp vm places roots budget
  have br := reading_of_ceiling T C S deg Dc k r pCap capError extra a e
    (difference s n t M r dim height vp vm gp gm (translates s n t M dim dimR) dimR)
    hdeg hS hDc (ceiling_paid Dc k r pCap a e) budget
  have cap := archimedean_of_roots F G deg S _ _ K hdeg br.andE₁ roots
  exact TerminalSignedProducer.scalar_short s t M q R P dim d dimR f Z A B y height gp gm
    x T C₀ S deg _ _ Dc extra srcF srcG large hM obs hdeg hS br.andE₁ hDc
    (nonzero_of_rank F G deg fullRank) places cap br.andE₂

#print axioms reading_of_ceiling
#print axioms scalar11_of_signed_ceiling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedCeiling
