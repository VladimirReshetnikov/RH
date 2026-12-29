import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.LocalLatticeConjugationAndCells
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPowerRadius
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPowerProduct
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarRows
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialGram
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalEmbeddedBound
import IPRADerivations.Foundations.CorrectedNormRateBounds

/-! # Single-rank local conjugation and corrected Gram norm bounds

Extracts and generalizes to arbitrary arity `n` strictly outside `GRH/` with
zero `GRH/` imports:
1. Single-rank local conjugation checks (`TerminalLocalSingleRank`):
   `singleRankFull`, `singleRankTests`, `singleRank_checked`, and
   `singleRank_signedBounds`.
2. Cleared archimedean bounds from `bounded` and `RationalLogarithmRate.under`:
   `signedArchimedean_of_bounded` and `signedArchimedean_of_rate_cap`.
3. `GramRates` denominator positivity helpers (`gramRates_gram_positive`,
   `gramRates_denominator_positive`).
4. `CorrectedGramData (n : ℕ)` generalizing `TerminalCorrectedGram`,
   `TerminalCorrectedSamples.separate`, `TerminalLatticeSampleRates`,
   `TerminalCorrectedGramUnitBounds`, and `TerminalCorrectedGramRates`:
   `input_at`, `factors`, `unit`, `places`, `q_nonzero`, `separate`,
   `bounded_at_rates`, `norms_of_unit_bounds`, `log_of_norms`,
   `signedArchimedean_of_norms`, and `signedArchimedean_of_unit_bounds`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms

open_ipra
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicNorm (input)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal
  (bound_congr bounded_power bounded_product)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalTransposeRank (embedded)
open _root_.LeanProofs.IPRA.Analysis.LocalLatticeConjugationAndCells
  (localBasis localCellPriced localConjugateProgram localConjugationTests
   localConjugation_signedBounds localNewtonExtra)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (GramRates toGramRates toGramRates_positive toGramRates_under_padded_arch)
open _root_.LeanProofs.IPRA.Analysis.RationalDeterminantPrimeProduct
  (determinant_numerator_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalEmbeddedBound (cleared_bound)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (bounded_at_rate bottom logBound log_of_power_cap top under under_one under_weaken)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct (element factorization valuation)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm
  (inverseCheck multiplicationMatrix norm norm_nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalPolynomialGram (gram)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero value)
open _root_.LeanProofs.IPRA.Analysis.RationalRowSpanGaussianEmbedding (matrix)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power_embedding)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (ready rows scalar shaped)
open _root_.LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer
  (placeCeilingBottom placeCeilingTop signedArchimedean)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open _root_.LeanProofs.IPRA.Foundations.CorrectedNormRateBounds
  (gramRate_denom_pos pw_triple_distribute targetAt_nonneg)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation
  (HeightBudget budgetScale budgetScale_pos targetAt)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prime_two_here : Γ ⊢[PRAAx] prime (two : PTm n) := by
  have d := _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_dvd (Γ := Γ) (zero : PTm n)
  have e : Γ ⊢[PRAAx] _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf (succ (succ (zero : PTm n))) ≐ two :=
    le_antisymm (Prf.andE₂ d) (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.two_le_lpf _)
  exact _root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr e
    (_root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_prime _)

-- ============================================================================
-- Section 1: Single-rank local conjugation (`TerminalLocalSingleRank`)
-- ============================================================================

def singleRankFull (B m : PTm n) : Fm PTm n := rank (matrix B m m) m m ≐ m

def singleRankTests (a E : ZB) (A m F : PTm 1) (B : PTm 2) (N x : PTm n) : Fm PTm n :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    singleRankFull (inst2 B (var 0) z) (scalarAt m z) ⋏
    localCellPriced a E F (var 0) (scalarAt m z) z (inst2 (localConjugateProgram A m F B) (var 0) z))

/-- One rank computation per local basis implies full rank for its transpose as well. -/
theorem singleRank_checked (a E : ZB) (A m F : PTm 1) (B : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] singleRankTests a E A m F B N x) :
    Γ ⊢[PRAAx] localConjugationTests a E A m F B N x := by
  dsimp only [localConjugationTests]
  ipra_enter [hi, hp]
  have row := (h.allOpen.wk.wk.impE hi).impE hp
  exact .andI (.andI row.andE₁ (embedded _ _ row.andE₁)) row.andE₂

/-- End-to-end deduction of `signedBounds` directly from single-rank local conjugation tests. -/
theorem singleRank_signedBounds (a E : ZB) (A m F : PTm 1) (B : PTm 2)
    (N C : PTm 1) {Δ : List (Fm PTm 1)}
    (hn : Δ ⊢[PRAAx] nonzero (determinant A m))
    (hN_le_C : Δ ⊢[PRAAx] le (N + localNewtonExtra (determinant A m)) C)
    (h : Δ ⊢[PRAAx] singleRankTests a E A m F B
      (N + localNewtonExtra (determinant A m)) (var 0)) :
    Δ ⊢[PRAAx] signedBounds
      (_root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable.table
        (_root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain.net a (fees E one m) (m * F))
        (N + localNewtonExtra (determinant A m)) C (var 0))
      C (determinant A m) (m * F) m :=
  localConjugation_signedBounds a E A m F B N C hn hN_le_C
    (singleRank_checked a E A m F B _ (var 0) h)

-- ============================================================================
-- Section 2: Cleared archimedean bounds from `bounded` and `under`
-- ============================================================================

/-- Convert a Gaussian metric bound `bounded (embed x) U V` into `signedArchimedean x S U V`. -/
theorem signedArchimedean_of_bounded (x S U V : PTm n)
    (hv : Γ ⊢[PRAAx] le one V)
    (hb : Γ ⊢[PRAAx] bounded (embed x) U V) :
    Γ ⊢[PRAAx] signedArchimedean x S U V := by
  have hp : Γ ⊢[PRAAx] bounded
      (embed (_root_.LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding.power x S))
      (pw U S) (pw V S) :=
    bound_congr (power_embedding x S).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_power (embed x) U V S hv hb)
  exact cleared_bound _ (pw U S) (pw V S) (pw_one_le hv S) hp

/-- Deduce `signedArchimedean` at `placeCeilingTop`/`placeCeilingBottom` from a rate bound. -/
theorem signedArchimedean_of_rate_cap (x S m A B D : PTm n) (v : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (rate : Γ ⊢[PRAAx] under A B D v)
    (hb : Γ ⊢[PRAAx] bounded (embed x) (pw A m) (pw B m)) :
    Γ ⊢[PRAAx] signedArchimedean x S (placeCeilingTop D m v) (placeCeilingBottom D m v) := by
  have htop := bounded_at_rate m hD rate hb
  exact signedArchimedean_of_bounded x S (pw (top D v) m) (pw (bottom D v) m)
    (pw_one_le (_root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate.paid D v hD).andE₁.andE₂ m)
    htop

-- ============================================================================
-- Section 3: `GramRates` denominator positivity
-- ============================================================================

theorem gramRates_gram_positive (z : GramRates n) (k r : PTm n)
    (pos : Γ ⊢[PRAAx] z.positive) :
    Γ ⊢[PRAAx] le one (z.gramDen k r) :=
  (gramRate_denom_pos z.selectedDen z.shortDen z.gammaDen z.volumeDen k r
    pos.andE₁ pos.andE₂.andE₁ pos.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂).andE₁

theorem gramRates_denominator_positive (z : GramRates n) (k r : PTm n)
    (pos : Γ ⊢[PRAAx] z.positive) :
    Γ ⊢[PRAAx] le one (z.denominator k r) :=
  (gramRate_denom_pos z.selectedDen z.shortDen z.gammaDen z.volumeDen k r
    pos.andE₁ pos.andE₂.andE₁ pos.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂).andE₂

-- ============================================================================
-- Section 4: `CorrectedGramData` (arbitrary arity `n`)
-- ============================================================================

/-- Data defining a crossed Gram determinant corrected by gamma and volume multipliers. -/
structure CorrectedGramData (n : ℕ) where
  modulus : PTm n
  degree : PTm n
  left : PTm n
  right : PTm n
  rowCount : PTm n
  columnCount : PTm n
  entryDegree : PTm n
  gamma : PTm n
  volume : PTm n

namespace CorrectedGramData

variable (a : CorrectedGramData n)

def F : PTm n := rows a.modulus a.degree
def G : PTm n := rows a.gamma a.degree
def Z : PTm n := rows a.volume a.degree
def pairing : PTm n := gram a.left a.right a.entryDegree a.rowCount a.columnCount
def D : PTm n := scalar a.modulus a.degree a.pairing a.columnCount (a.entryDegree + a.entryDegree)
def auxiliary (r : PTm n) : PTm n := monus a.columnCount r
def H (r : PTm n) : PTm n := element a.F a.D a.G a.Z a.degree (a.auxiliary r)
def A (r : PTm n) : PTm n := multiplicationMatrix a.F (a.H r) a.degree
def q (r : PTm n) : PTm n := determinant (a.A r) a.degree

def unitTest (X Y : PTm n) : Fm PTm n := inverseCheck a.F X (rows Y a.degree) a.degree ≐ one

def normBound (X U V : PTm n) : Fm PTm n :=
  bounded (embed (norm a.F X a.degree)) (pw U a.degree) (pw V a.degree)

def gramNormBound (r : PTm n) (z : GramRates n) : Fm PTm n :=
  a.normBound a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r)

def norms (r : PTm n) (z : GramRates n) : Fm PTm n :=
  a.gramNormBound r z ⋏
  a.normBound a.G z.gammaNum z.gammaDen ⋏
  a.normBound a.Z z.volumeNum z.volumeDen

theorem input_at (r : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree) :
    Γ ⊢[PRAAx] input a.F (a.H r) a.degree zero zero :=
  .andI hm (.andI (shaped _ _) (_root_.LeanProofs.IPRA.Analysis.RationalMonicPowerProduct.shaped _ _ _ _ _ _))

theorem factors (r : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree) :
    Γ ⊢[PRAAx] embed (a.q r) ≐
      qmul (qmul (embed (norm a.F a.D a.degree))
        (_root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.power
          (embed (norm a.F a.G a.degree)) (a.auxiliary r)))
        (embed (norm a.F a.Z a.degree)) :=
  factorization a.F a.D a.G a.Z a.degree (a.auxiliary r) hm
    (sequence_length _ _ _) (shaped _ _) (ready _ _ _ _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _)

theorem unit (X Y : PTm n) (h : Γ ⊢[PRAAx] a.unitTest X Y) :
    Γ ⊢[PRAAx] nonzero (norm a.F X a.degree) :=
  determinant_numerator_positive (multiplicationMatrix a.F X a.degree) a.degree
    (norm_nonzero a.F X (rows Y a.degree) a.degree h)

theorem places (p r U V W : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hd : Γ ⊢[PRAAx] a.unitTest a.D U)
    (hg : Γ ⊢[PRAAx] a.unitTest a.G V) (hz : Γ ⊢[PRAAx] a.unitTest a.Z W) :
    Γ ⊢[PRAAx] nonzero (a.q r) ⋏ ZT.eq (value p (a.q r))
      (value p (norm a.F a.D a.degree) + ZT.ofNat (a.auxiliary r) * value p (norm a.F a.G a.degree)
        + value p (norm a.F a.Z a.degree)) :=
  valuation p a.F a.D a.G a.Z a.degree (a.auxiliary r) hp hm
    (sequence_length _ _ _) (shaped _ _) (ready _ _ _ _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _)
    (a.unit _ _ hd) (a.unit _ _ hg) (a.unit _ _ hz)

/-- Nonvanishing of `a.q r` follows from unit tests on `D`, `G`, and `Z` with no prime parameter. -/
theorem q_nonzero (r U V W : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hd : Γ ⊢[PRAAx] a.unitTest a.D U)
    (hg : Γ ⊢[PRAAx] a.unitTest a.G V) (hz : Γ ⊢[PRAAx] a.unitTest a.Z W) :
    Γ ⊢[PRAAx] nonzero (a.q r) :=
  (a.places two r U V W prime_two_here hm hd hg hz).andE₁

/-- Combine separate norm bounds on `D`, `G`, and `Z` into a bound on `a.q r`. -/
theorem separate (r U V A B C E L M : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hv : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] le one B)
    (he : Γ ⊢[PRAAx] le one E) (hp : Γ ⊢[PRAAx] le one M)
    (hd : Γ ⊢[PRAAx] bounded (embed (norm a.F a.D a.degree)) (pw A a.degree) (pw B a.degree))
    (hg : Γ ⊢[PRAAx] bounded (embed (norm a.F a.G a.degree)) (pw C a.degree) (pw E a.degree))
    (hz : Γ ⊢[PRAAx] bounded (embed (norm a.F a.Z a.degree)) (pw L a.degree) (pw M a.degree))
    (h : Γ ⊢[PRAAx] le (A * pw C (a.auxiliary r) * L * V) (U * (B * pw E (a.auxiliary r) * M))) :
    Γ ⊢[PRAAx] bounded (embed (a.q r)) (pw U a.degree) (pw V a.degree) := by
  let m := a.degree
  let u := a.auxiliary r
  have mid := bounded_power _ _ _ u (pw_one_le he m) hg
  have first := bounded_product _ _ _ _ _ _ (pw_one_le hb m) (pw_one_le (pw_one_le he m) u) hd mid
  have last := bounded_product _ _ _ _ _ _
    (Common.one_le_mul _ _ (pw_one_le hb m) (pw_one_le (pw_one_le he m) u))
    (pw_one_le hp m) first hz
  have eq := bound_congr (a.factors r hm).eqSymm
    (pw_triple_distribute A C L u m).eqSymm
    (pw_triple_distribute B E M u m).eqSymm last
  exact _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (pw_one_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hb (pw_one_le he u)) hp) m)
    (pw_one_le hv m) (le_congr (pw_mul_bases _ _ _) (pw_mul_bases _ _ _) (pw_le_pw m h)) eq

/-- Lift factorwise `norms r z` to a single metric bound on `embed (a.q r)`. -/
theorem bounded_at_rates (r : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (pos : Γ ⊢[PRAAx] z.positive)
    (hn : Γ ⊢[PRAAx] a.norms r z) :
    Γ ⊢[PRAAx] bounded (embed (a.q r))
      (pw (z.numerator a.columnCount r) a.degree)
      (pw (z.denominator a.columnCount r) a.degree) := by
  let k := a.columnCount
  have hv := gramRates_denominator_positive z k r pos
  exact a.separate r (z.numerator k r) (z.denominator k r) (z.gramNum k r) (z.gramDen k r)
    z.gammaNum z.gammaDen z.volumeNum z.volumeDen hm hv (gramRates_gram_positive z k r pos)
    pos.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂ hn.andE₁ hn.andE₂.andE₁ hn.andE₂.andE₂ (le_refl _)

/-- At nonnegative gamma and volume archimedean prices, unit norm bounds suffice for `G` and `Z`. -/
theorem norms_of_unit_bounds (r D : PTm n) (b : HeightBudget n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.gammaArch)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.volumeArch)
    (gram : Γ ⊢[PRAAx] a.gramNormBound r (toGramRates b D (a.auxiliary r)))
    (gamma : Γ ⊢[PRAAx] a.normBound a.G one one)
    (volume : Γ ⊢[PRAAx] a.normBound a.Z one one) :
    Γ ⊢[PRAAx] a.norms r (toGramRates b D (a.auxiliary r)) := by
  let u := a.auxiliary r
  let K := budgetScale D u
  have hk := budgetScale_pos D u hD
  have correction (X : PTm n) (α : ZT n) (ha : Γ ⊢[PRAAx] zle (ZT.ofNat zero) α)
      (h : Γ ⊢[PRAAx] a.normBound X one one) :
      Γ ⊢[PRAAx] a.normBound X (top K (targetAt u α)) (bottom K (targetAt u α)) :=
    bounded_at_rate a.degree hk (under_weaken hk (under_one K hk) (targetAt_nonneg u α ha)) h
  exact .andI gram (.andI (correction a.G b.gammaArch hg gamma) (correction a.Z b.volumeArch hv volume))

/-- Logarithmic bound on `a.q r` from `norms` at the budget's Gram rates. -/
theorem log_of_norms (r P D : PTm n) (b : HeightBudget n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hD : Γ ⊢[PRAAx] le one D)
    (nz : Γ ⊢[PRAAx] nonzero (a.q r))
    (hn : Γ ⊢[PRAAx] a.norms r (toGramRates b D (a.auxiliary r))) :
    Γ ⊢[PRAAx] logBound (a.q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have cap := a.bounded_at_rates r (toGramRates b D (a.auxiliary r)) hm
    (toGramRates_positive b D (a.auxiliary r) hD) hn
  exact log_of_power_cap a.degree P hD nz cap (toGramRates_under_padded_arch b a.columnCount r D hD)

/-- Cleared archimedean bound at `placeCeilingTop`/`placeCeilingBottom` from `norms`. -/
theorem signedArchimedean_of_norms (r S D : PTm n) (b : HeightBudget n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hD : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] a.norms r (toGramRates b D (a.auxiliary r))) :
    Γ ⊢[PRAAx] signedArchimedean (a.q r) S
      (placeCeilingTop D a.degree (b.padded.arch (a.auxiliary r)))
      (placeCeilingBottom D a.degree (b.padded.arch (a.auxiliary r))) := by
  have cap := a.bounded_at_rates r (toGramRates b D (a.auxiliary r)) hm
    (toGramRates_positive b D (a.auxiliary r) hD) hn
  exact signedArchimedean_of_rate_cap (a.q r) S a.degree _ _ D (b.padded.arch (a.auxiliary r))
    hD (toGramRates_under_padded_arch b a.columnCount r D hD) cap

/-- Cleared archimedean bound directly from `gramNormBound` and unit norm bounds on `G` and `Z`. -/
theorem signedArchimedean_of_unit_bounds (r S D : PTm n) (b : HeightBudget n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hD : Γ ⊢[PRAAx] le one D)
    (hg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.gammaArch)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.volumeArch)
    (gram : Γ ⊢[PRAAx] a.gramNormBound r (toGramRates b D (a.auxiliary r)))
    (gamma : Γ ⊢[PRAAx] a.normBound a.G one one)
    (volume : Γ ⊢[PRAAx] a.normBound a.Z one one) :
    Γ ⊢[PRAAx] signedArchimedean (a.q r) S
      (placeCeilingTop D a.degree (b.padded.arch (a.auxiliary r)))
      (placeCeilingBottom D a.degree (b.padded.arch (a.auxiliary r))) :=
  a.signedArchimedean_of_norms r S D b hm hD
    (a.norms_of_unit_bounds r D b hD hg hv gram gamma volume)

end CorrectedGramData

#print axioms singleRank_checked
#print axioms singleRank_signedBounds
#print axioms signedArchimedean_of_bounded
#print axioms signedArchimedean_of_rate_cap
#print axioms gramRates_gram_positive
#print axioms gramRates_denominator_positive
#print axioms CorrectedGramData.input_at
#print axioms CorrectedGramData.factors
#print axioms CorrectedGramData.unit
#print axioms CorrectedGramData.places
#print axioms CorrectedGramData.q_nonzero
#print axioms CorrectedGramData.separate
#print axioms CorrectedGramData.bounded_at_rates
#print axioms CorrectedGramData.norms_of_unit_bounds
#print axioms CorrectedGramData.log_of_norms
#print axioms CorrectedGramData.signedArchimedean_of_norms
#print axioms CorrectedGramData.signedArchimedean_of_unit_bounds

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms
