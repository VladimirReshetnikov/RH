import IPRADerivations.Algebra.PolynomialWords.QuotientUnits
import IPRADerivations.Combinatorics.WeightedTests.SpreadGramPermutationEquality

/-! # Chinese Remainder Theorem and unit-count multiplicativity for monic polynomial words

General Chinese Remainder Theorem over `𝔽_p[X]` for a factored monic polynomial
`(N, H)` with `N ≐ d + e` (`d, e ≥ 1`, `p ≥ 2`) and
`pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H`, proved in iPRA
with zero `GRH/` imports:

- `rmod_factor_left`, `rmod_factor_right`: reducing modulo `(N, H)` at working width
  `WordField.width N` before reducing modulo `(d, D)` or `(e, E)` leaves the residue
  unchanged on products and CRT words below `p^{N + N}`;
- `proj_mul_left`, `proj_mul_right`, `proj_one`: the quotient projections
  `x ↦ rmod p N d D x` and `x ↦ rmod p N e E x` are unital multiplicative
  homomorphisms from `WordField.mul p N H` to `WordField.mul p d D` and `WordField.mul p e E`;
- `polyCRT`, `polyCRT_lt`, `polyCRT_left`, `polyCRT_right`, `polyCRT_proj`: given Bézout
  multipliers `U < p^d`, `V < p^e` with
  `padd p (WordField.width N) (pmul p (WordField.width N) U (fullWord p e E))
    (pmul p (WordField.width N) V (fullWord p d D)) ≐ one`,
  `polyCRT` is a two-sided inverse to `(x ↦ rmod p N d D x, x ↦ rmod p N e E x)` between
  `[0, p^d) × [0, p^e)` and `[0, p^N)`;
- `hasInverse_polyCRT`: a word `x < p^N` is a unit modulo `(N, H)` if and only if its
  projections are units modulo `(d, D)` and `(e, E)`;
- `units_coprime_product`: `QuotientUnits.units p N H ≐ units p d D * units p e E`;
- `units_irreducible_factor`: when `(d, D)` is an irreducible monic polynomial
  (`WordField.valid p d D`) not dividing `(e, E)`
  (`neg (rmod p (succ N) d D (fullWord p e E) ≐ zero)`), Bézout witnesses exist
  automatically via `residue_inverse_of_initial_residue`, yielding
  `units p N H ≐ monus (pw p d) one * units p e E`. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Algebra.PolynomialWords.ChineseRemainder

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open HeckeColengthMonicWordMultiplication (monic_remainder_widen)
open HeckeColengthFiniteInvolution (boundedLeftInverse)
open SpreadGramPermutation (reindex_eq)
open LeanProofs.IPRA.BlockSum (flatB flat_at flatten)
open QuotientUnits
  (hasInverse parameters units subst_parameters sg_hasInverse_eq hasInverse_cases
   unit_of_mul_one mul_inv_of_unit field_units)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Arithmetic and width helpers -/

private theorem le_sub_width {d v M : PTm n} (h : Γ ⊢[PRAAx] le (d + v) M) :
    Γ ⊢[PRAAx] le v (monus M d) :=
  le_congr (.eqRefl _) (Common.monus_of_eq ((eq_add_of_le h).eqTrans (add_assoc _ _ _))).eqSymm
    (le_add_right _ _)

private theorem le_left_of_eq_add {N d e : PTm n} (hN : Γ ⊢[PRAAx] N ≐ d + e) :
    Γ ⊢[PRAAx] le d N :=
  le_congr (.eqRefl d) hN.eqSymm (le_add_right d e)

private theorem le_right_of_eq_add {N d e : PTm n} (hN : Γ ⊢[PRAAx] N ≐ d + e) :
    Γ ⊢[PRAAx] le e N :=
  le_congr (.eqRefl e) hN.eqSymm (le_add_left e d)

private theorem pmul_widen (q M₁ M₂ A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hM : Γ ⊢[PRAAx] le M₁ M₂)
    (hSmall : Γ ⊢[PRAAx] lt (pmul q M₂ A B) (pw q M₁)) :
    Γ ⊢[PRAAx] pmul q M₁ A B ≐ pmul q M₂ A B := by
  refine word_ext hq (pmul_lt _ _ _ _ hq) hSmall ?_
  simp only [shf_pmul]
  let Δ := lt (var 0) (Syn.shift M₁) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have hl : Δ ⊢[PRAAx] lt (var 0) (Syn.shift M₁) := Prf.hyp0
  have hi := lt_of_lt_of_le hl (Order.shift_le hM).wk
  exact (pmul_coef _ _ _ _ hq' hl).eqTrans (pmul_coef _ _ _ _ hq' hi).eqSymm

private theorem width_succ_le (N : PTm n) :
    Γ ⊢[PRAAx] le (succ N) (WordField.width N) := by
  ipra_le! using [WordField.width]

private theorem width_double_le (N : PTm n) :
    Γ ⊢[PRAAx] le (N + N) (WordField.width N) := by
  ipra_le! using [WordField.width]

private theorem width_mono {d N : PTm n} (hdN : Γ ⊢[PRAAx] le d N) :
    Γ ⊢[PRAAx] le (WordField.width d) (WordField.width N) := by
  unfold WordField.width
  ipra_le 3 * sl hdN

private theorem factor_at_width {p N d e D E H : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H) :
    Γ ⊢[PRAAx] pmul p (WordField.width N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H := by
  have hp := le_trans Common.one_le_two hp2
  have hsum : Γ ⊢[PRAAx] le (succ d + succ e) (succ (succ N)) := by
    ipra_le 0 with natEq hN
  have hSmall : Γ ⊢[PRAAx] lt (pmul p (WordField.width N) (fullWord p d D) (fullWord p e E))
      (pw p (succ N)) :=
    pmul_low_of_le_succ hp (full_lt hp2 hD) (full_lt hp2 hE) hsum (width_succ_le N)
  exact (pmul_widen p (succ N) (WordField.width N) _ _ hp (width_succ_le N) hSmall).eqSymm.eqTrans hfact

private theorem factor_comm {p N d e D E H : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p)
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H) :
    Γ ⊢[PRAAx] pmul p (succ N) (fullWord p e E) (fullWord p d D) ≐ fullWord p N H :=
  (pmul_comm p (succ N) _ _ (le_trans Common.one_le_two hp2)).eqTrans hfact

/-! ## Factor residue projections and ring homomorphism laws -/

/-- Reducing `A < p^{N + N}` modulo `(N, H)` at `WordField.width N` preserves its
residue modulo the left factor `(d, D)`. -/
theorem rmod_factor_left {p N d e D E H A : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (_hd1 : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (hA : Γ ⊢[PRAAx] lt A (pw p (N + N))) :
    Γ ⊢[PRAAx] rmod p (WordField.width N) d D (rmod p (WordField.width N) N H A) ≐
      rmod p (WordField.width N) d D A := by
  let W := WordField.width N
  have hp := le_trans Common.one_le_two hp2
  have hdN := le_left_of_eq_add hN
  have hNW : Γ ⊢[PRAAx] le N W := WordField.fits N
  have hdW : Γ ⊢[PRAAx] le d W := le_trans hdN hNW
  have hNNW : Γ ⊢[PRAAx] le (N + N) W := width_double_le N
  have hAW : Γ ⊢[PRAAx] lt A (pw p W) := lt_of_lt_of_le hA (pw_le_pw_exp hp hNNW)
  have hfactW := factor_at_width hp2 hN hD hE hfact
  let Q := qmod p W N H A
  let R := rmod p W N H A
  have hQ : Γ ⊢[PRAAx] lt Q (pw p N) := qmod_small hp2 hH hNW hNNW hA
  have hZsub : Γ ⊢[PRAAx] le (d + (N + succ e)) W := by
    dsimp only [W, WordField.width]
    ipra_le (Groth.ι (IPRA.Q.mk Γ N)) with natEq hN
  have hZfit : Γ ⊢[PRAAx] le (N + succ e) W := le_trans (le_add_left _ d) hZsub
  have hZ : Γ ⊢[PRAAx] lt (pmul p W Q (fullWord p e E)) (pw p (N + succ e)) :=
    pmul_low hp hQ (full_lt hp2 hE) hZfit
  have hZmon : Γ ⊢[PRAAx] lt (pmul p W Q (fullWord p e E)) (pw p (monus W d)) :=
    lt_of_lt_of_le hZ (pw_le_pw_exp hp (le_sub_width hZsub))
  have hmul : Γ ⊢[PRAAx] pmul p W Q (fullWord p N H) ≐
      pmul p W (pmul p W Q (fullWord p e E)) (fullWord p d D) :=
    (four_congr mulProg (.eqRefl p) (.eqRefl W) (.eqRefl Q) hfactW.eqSymm).eqTrans
      ((four_congr mulProg (.eqRefl p) (.eqRefl W) (.eqRefl Q) (pmul_comm p W _ _ hp)).eqTrans
        (pmul_assoc p W Q (fullWord p e E) (fullWord p d D) hp).eqSymm)
  have hsplit : Γ ⊢[PRAAx] padd p W R (pmul p W (pmul p W Q (fullWord p e E)) (fullWord p d D)) ≐ A :=
    (four_congr addProg (.eqRefl p) (.eqRefl W) (.eqRefl R) hmul.eqSymm).eqTrans
      (msplit hp2 hH hNW A hAW)
  have hRW : Γ ⊢[PRAAx] lt R (pw p W) := rmod_ltN hp2 hH hNW A hAW
  exact (padd_zero_right p W hp (rmod_ltN hp2 hD hdW R hRW)).eqSymm.eqTrans
    ((four_congr addProg (.eqRefl p) (.eqRefl W) (.eqRefl _)
      (red_mul_zero hp2 hD hdW hZmon).eqSymm).eqTrans
      ((red_add hp2 hD hdW hRW (pmul_lt p W _ _ hp)).eqSymm.eqTrans
        (rmod_congr_arg hsplit)))

/-- Reducing `A < p^{N + N}` modulo `(N, H)` at `WordField.width N` preserves its
residue modulo the right factor `(e, E)`. -/
theorem rmod_factor_right {p N d e D E H A : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (he1 : Γ ⊢[PRAAx] le one e)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (hA : Γ ⊢[PRAAx] lt A (pw p (N + N))) :
    Γ ⊢[PRAAx] rmod p (WordField.width N) e E (rmod p (WordField.width N) N H A) ≐
      rmod p (WordField.width N) e E A :=
  rmod_factor_left hp2 he1 (hN.eqTrans (add_comm d e)) hE hD hH (factor_comm hp2 hfact) hA

/-- For `x < p^N` with `d ≤ N`, residue reduction modulo `(d, D)` at width `N` agrees
with reduction at `WordField.width N`. -/
theorem proj_widen {p N d D x : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hdN : Γ ⊢[PRAAx] le d N)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p N)) :
    Γ ⊢[PRAAx] rmod p (WordField.width N) d D x ≐ rmod p N d D x :=
  monic_remainder_widen p d D N (WordField.width N) x hp2 hD hdN (WordField.fits N) hx

/-- Projection `x ↦ rmod p N d D x` preserves `WordField.mul`. -/
theorem proj_mul_left {p N d e D E H a b : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (ha : Γ ⊢[PRAAx] lt a (pw p N)) (hb : Γ ⊢[PRAAx] lt b (pw p N)) :
    Γ ⊢[PRAAx] rmod p N d D (WordField.mul p N H a b) ≐
      WordField.mul p d D (rmod p N d D a) (rmod p N d D b) := by
  let W := WordField.width N
  have hp := le_trans Common.one_le_two hp2
  have hdN := le_left_of_eq_add hN
  have hdW : Γ ⊢[PRAAx] le d W := le_trans hdN (WordField.fits N)
  have hNNW : Γ ⊢[PRAAx] le (N + N) W := width_double_le N
  have hab : Γ ⊢[PRAAx] lt (pmul p W a b) (pw p (N + N)) := pmul_low hp ha hb hNNW
  have hm_lt : Γ ⊢[PRAAx] lt (WordField.mul p N H a b) (pw p N) :=
    rmod_lt hp2 hH (WordField.fits N) _ (pmul_lt p W a b hp)
  have ha' : Γ ⊢[PRAAx] lt a (pw p (d + e)) :=
    lt_congr (.eqRefl a) (congrAp2 powF hN (.eqRefl p)) ha
  have hb' : Γ ⊢[PRAAx] lt b (pw p (d + e)) :=
    lt_congr (.eqRefl b) (congrAp2 powF hN (.eqRefl p)) hb
  have hfit1 : Γ ⊢[PRAAx] le (d + e + N) W :=
    le_congr (congrAdd hN (.eqRefl N)) (.eqRefl W) hNNW
  have hfit2 : Γ ⊢[PRAAx] le (d + e + d) W :=
    le_trans (Common.add_le_add (le_refl (d + e)) hdN) hfit1
  have hra_lt : Γ ⊢[PRAAx] lt (rmod p W d D a) (pw p d) :=
    rmod_lt hp2 hD hdW a (lt_of_lt_of_le ha (pw_le_pw_exp hp (WordField.fits N)))
  have hrb_lt : Γ ⊢[PRAAx] lt (rmod p W d D b) (pw p d) :=
    rmod_lt hp2 hD hdW b (lt_of_lt_of_le hb (pw_le_pw_exp hp (WordField.fits N)))
  have step1 : Γ ⊢[PRAAx] rmod p N d D (WordField.mul p N H a b) ≐ rmod p W d D (pmul p W a b) :=
    (proj_widen hp2 hdN hD hm_lt).eqSymm.eqTrans
      (rmod_factor_left hp2 hd1 hN hD hE hH hfact hab)
  have step2 : Γ ⊢[PRAAx] rmod p W d D (pmul p W a b) ≐
      rmod p W d D (pmul p W (rmod p W d D a) (rmod p W d D b)) :=
    (red_mul hp2 hD hdW ha' hb hfit1).eqTrans
      ((rmod_congr_arg (pmul_comm p W _ b hp)).eqTrans
        ((red_mul hp2 hD hdW hb' hra_lt hfit2).eqTrans
          (rmod_congr_arg (pmul_comm p W _ _ hp))))
  have hddWd : Γ ⊢[PRAAx] le (d + d) (WordField.width d) := by ipra_le! using [WordField.width]
  have hddW : Γ ⊢[PRAAx] le (d + d) W := le_trans hddWd (width_mono hdN)
  have hprod_dd : Γ ⊢[PRAAx] lt (pmul p W (rmod p N d D a) (rmod p N d D b)) (pw p (d + d)) :=
    pmul_low hp (lt_congr (proj_widen hp2 hdN hD ha) (.eqRefl _) hra_lt)
      (lt_congr (proj_widen hp2 hdN hD hb) (.eqRefl _) hrb_lt) hddW
  have hpmul_eq : Γ ⊢[PRAAx] pmul p (WordField.width d) (rmod p N d D a) (rmod p N d D b) ≐
      pmul p W (rmod p N d D a) (rmod p N d D b) :=
    pmul_widen p (WordField.width d) W _ _ hp (width_mono hdN)
      (lt_of_lt_of_le hprod_dd (pw_le_pw_exp hp hddWd))
  have step3 : Γ ⊢[PRAAx] rmod p W d D (pmul p W (rmod p W d D a) (rmod p W d D b)) ≐
      WordField.mul p d D (rmod p N d D a) (rmod p N d D b) :=
    (rmod_congr_arg (four_congr mulProg (.eqRefl p) (.eqRefl W)
      (proj_widen hp2 hdN hD ha) (proj_widen hp2 hdN hD hb))).eqTrans
      ((monic_remainder_widen p d D (WordField.width d) W _ hp2 hD (WordField.fits d)
        (width_mono hdN) (lt_of_lt_of_le hprod_dd (pw_le_pw_exp hp hddWd))).eqTrans
        (rmod_congr_arg hpmul_eq.eqSymm))
  exact step1.eqTrans (step2.eqTrans step3)

/-- Projection `x ↦ rmod p N e E x` preserves `WordField.mul`. -/
theorem proj_mul_right {p N d e D E H a b : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (he1 : Γ ⊢[PRAAx] le one e)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (ha : Γ ⊢[PRAAx] lt a (pw p N)) (hb : Γ ⊢[PRAAx] lt b (pw p N)) :
    Γ ⊢[PRAAx] rmod p N e E (WordField.mul p N H a b) ≐
      WordField.mul p e E (rmod p N e E a) (rmod p N e E b) :=
  proj_mul_left hp2 he1 (hN.eqTrans (add_comm d e)) hE hD hH (factor_comm hp2 hfact) ha hb

/-- Projection modulo `(d, D)` maps `1` to `1` when `d ≥ 1` and `d ≤ M`. -/
theorem proj_one {p M d D : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d)
    (hdM : Γ ⊢[PRAAx] le d M) (hD : Γ ⊢[PRAAx] lt D (pw p d)) :
    Γ ⊢[PRAAx] rmod p M d D one ≐ one :=
  rmod_low hp2 hD hdM (lt_of_lt_of_le hp2 (le_base_pw hd1))

/-! ## Explicit Chinese Remainder reconstruction -/

/-- First Bézout idempotent word `U · (X^e + E)` at working width `WordField.width N`. -/
def crtIdemLeft (p N e E U : PTm n) : PTm n :=
  pmul p (WordField.width N) U (fullWord p e E)

/-- Second Bézout idempotent word `V · (X^d + D)` at working width `WordField.width N`. -/
def crtIdemRight (p N d D V : PTm n) : PTm n :=
  pmul p (WordField.width N) V (fullWord p d D)

/-- Polynomial Chinese Remainder lift of `(x₁, x₂) ∈ [0, p^d) × [0, p^e)` to `[0, p^N)`
using Bézout multipliers `(U, V)`. -/
def polyCRT (p N H d e D E U V x₁ x₂ : PTm n) : PTm n :=
  let W := WordField.width N
  rmod p W N H (padd p W
    (pmul p W x₁ (crtIdemLeft p N e E U))
    (pmul p W x₂ (crtIdemRight p N d D V)))

@[simp] theorem subst_crtIdemLeft {m : ℕ} (σ : Fin n → PTm m) (p N e E U : PTm n) :
    Syn.subst σ (crtIdemLeft p N e E U) =
      crtIdemLeft (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ E) (Syn.subst σ U) := by
  simp only [crtIdemLeft, pmul, subst_four, WordField.subst_width, subst_fullWord]

@[simp] theorem subst_crtIdemRight {m : ℕ} (σ : Fin n → PTm m) (p N d D V : PTm n) :
    Syn.subst σ (crtIdemRight p N d D V) =
      crtIdemRight (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ d) (Syn.subst σ D) (Syn.subst σ V) := by
  simp only [crtIdemRight, pmul, subst_four, WordField.subst_width, subst_fullWord]

@[simp] theorem subst_polyCRT {m : ℕ} (σ : Fin n → PTm m) (p N H d e D E U V x₁ x₂ : PTm n) :
    Syn.subst σ (polyCRT p N H d e D E U V x₁ x₂) =
      polyCRT (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ H) (Syn.subst σ d) (Syn.subst σ e)
        (Syn.subst σ D) (Syn.subst σ E) (Syn.subst σ U) (Syn.subst σ V)
        (Syn.subst σ x₁) (Syn.subst σ x₂) := by
  simp only [polyCRT, subst_rmod, padd, pmul, subst_four, WordField.subst_width,
    subst_crtIdemLeft, subst_crtIdemRight]

private theorem idem_left_lt {p N d e E U : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hE : Γ ⊢[PRAAx] lt E (pw p e)) (hU : Γ ⊢[PRAAx] lt U (pw p d)) :
    Γ ⊢[PRAAx] lt (crtIdemLeft p N e E U) (pw p N) := by
  have hp := le_trans Common.one_le_two hp2
  have hsum : Γ ⊢[PRAAx] le (d + succ e) (succ N) := by ipra_le 0 with natEq hN
  exact pmul_low_of_le_succ hp hU (full_lt hp2 hE) hsum (WordField.fits N)

private theorem idem_right_lt {p N d e D V : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hV : Γ ⊢[PRAAx] lt V (pw p e)) :
    Γ ⊢[PRAAx] lt (crtIdemRight p N d D V) (pw p N) :=
  idem_left_lt hp2 (hN.eqTrans (add_comm d e)) hD hV

private theorem idem_proj_self {p N d e D E U V : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hU : Γ ⊢[PRAAx] lt U (pw p d)) (hV : Γ ⊢[PRAAx] lt V (pw p e))
    (hbez : Γ ⊢[PRAAx] padd p (WordField.width N)
      (crtIdemLeft p N e E U) (crtIdemRight p N d D V) ≐ one) :
    (Γ ⊢[PRAAx] rmod p (WordField.width N) d D (crtIdemRight p N d D V) ≐ zero) ∧
    (Γ ⊢[PRAAx] rmod p (WordField.width N) d D (crtIdemLeft p N e E U) ≐ one) := by
  let W := WordField.width N
  have hp := le_trans Common.one_le_two hp2
  have hdN := le_left_of_eq_add hN
  have hdW : Γ ⊢[PRAAx] le d W := le_trans hdN (WordField.fits N)
  have hdeW : Γ ⊢[PRAAx] le (d + e) W := le_congr hN (.eqRefl W) (WordField.fits N)
  have hVmon : Γ ⊢[PRAAx] lt V (pw p (monus W d)) :=
    lt_of_lt_of_le hV (pw_le_pw_exp hp (le_sub_width hdeW))
  have hzero : Γ ⊢[PRAAx] rmod p W d D (crtIdemRight p N d D V) ≐ zero :=
    red_mul_zero hp2 hD hdW hVmon
  have hL_lt := lt_of_lt_of_le (idem_left_lt hp2 hN hE hU) (pw_le_pw_exp hp (WordField.fits N))
  have hR_lt := lt_of_lt_of_le (idem_right_lt hp2 hN hD hV) (pw_le_pw_exp hp (WordField.fits N))
  have hone : Γ ⊢[PRAAx] rmod p W d D (crtIdemLeft p N e E U) ≐ one :=
    (padd_zero_right p W hp (rmod_ltN hp2 hD hdW _ hL_lt)).eqSymm.eqTrans
      ((four_congr addProg (.eqRefl p) (.eqRefl W) (.eqRefl _) hzero.eqSymm).eqTrans
        ((red_add hp2 hD hdW hL_lt hR_lt).eqSymm.eqTrans
          ((rmod_congr_arg hbez).eqTrans (proj_one hp2 hd1 hdW hD))))
  exact ⟨hzero, hone⟩

/-- `polyCRT` always produces a canonical residue `< p^N`. -/
theorem polyCRT_lt {p N H d e D E U V x₁ x₂ : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hH : Γ ⊢[PRAAx] lt H (pw p N)) :
    Γ ⊢[PRAAx] lt (polyCRT p N H d e D E U V x₁ x₂) (pw p N) :=
  rmod_lt hp2 hH (WordField.fits N) _ (padd_lt _ _ _ _ (le_trans Common.one_le_two hp2))

/-- Projecting `polyCRT x₁ x₂` modulo `(d, D)` recovers `x₁ < p^d`. -/
theorem polyCRT_left {p N H d e D E U V x₁ x₂ : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (hU : Γ ⊢[PRAAx] lt U (pw p d)) (hV : Γ ⊢[PRAAx] lt V (pw p e))
    (hbez : Γ ⊢[PRAAx] padd p (WordField.width N)
      (crtIdemLeft p N e E U) (crtIdemRight p N d D V) ≐ one)
    (hx₁ : Γ ⊢[PRAAx] lt x₁ (pw p d)) (hx₂ : Γ ⊢[PRAAx] lt x₂ (pw p e)) :
    Γ ⊢[PRAAx] rmod p N d D (polyCRT p N H d e D E U V x₁ x₂) ≐ x₁ := by
  let W := WordField.width N
  have hp := le_trans Common.one_le_two hp2
  have hdN := le_left_of_eq_add hN
  have heN := le_right_of_eq_add hN
  have hdW : Γ ⊢[PRAAx] le d W := le_trans hdN (WordField.fits N)
  have hNNW : Γ ⊢[PRAAx] le (N + N) W := width_double_le N
  have hL := idem_left_lt hp2 hN hE hU
  have hR := idem_right_lt hp2 hN hD hV
  have hLde : Γ ⊢[PRAAx] lt (crtIdemLeft p N e E U) (pw p (d + e)) :=
    lt_congr (.eqRefl _) (congrAp2 powF hN (.eqRefl p)) hL
  have hRde : Γ ⊢[PRAAx] lt (crtIdemRight p N d D V) (pw p (d + e)) :=
    lt_congr (.eqRefl _) (congrAp2 powF hN (.eqRefl p)) hR
  have hx₁N := lt_of_lt_of_le hx₁ (pw_le_pw_exp hp hdN)
  have hx₂N := lt_of_lt_of_le hx₂ (pw_le_pw_exp hp heN)
  have ht1 : Γ ⊢[PRAAx] lt (pmul p W x₁ (crtIdemLeft p N e E U)) (pw p (N + N)) :=
    pmul_low hp hx₁N hL hNNW
  have ht2 : Γ ⊢[PRAAx] lt (pmul p W x₂ (crtIdemRight p N d D V)) (pw p (N + N)) :=
    pmul_low hp hx₂N hR hNNW
  have hraw : Γ ⊢[PRAAx] lt
      (padd p W (pmul p W x₁ (crtIdemLeft p N e E U)) (pmul p W x₂ (crtIdemRight p N d D V)))
      (pw p (N + N)) := padd_low hp ht1 ht2 hNNW
  have ⟨hIdemR, hIdemL⟩ := idem_proj_self hp2 hd1 hN hD hE hU hV hbez
  have hfitN : Γ ⊢[PRAAx] le (d + e + N) W :=
    le_congr (congrAdd hN (.eqRefl N)) (.eqRefl W) hNNW
  have hfit1 : Γ ⊢[PRAAx] le (d + e + d) W :=
    le_trans (Common.add_le_add (le_refl (d + e)) hdN) hfitN
  have hfit2 : Γ ⊢[PRAAx] le (d + e + e) W :=
    le_trans (Common.add_le_add (le_refl (d + e)) heN) hfitN
  have hx₁W := lt_of_lt_of_le hx₁ (pw_le_pw_exp hp hdW)
  have term1 : Γ ⊢[PRAAx] rmod p W d D (pmul p W x₁ (crtIdemLeft p N e E U)) ≐ x₁ :=
    (rmod_congr_arg (pmul_comm p W x₁ _ hp)).eqTrans
      ((red_mul hp2 hD hdW hLde hx₁ hfit1).eqTrans
        ((rmod_congr_arg ((four_congr mulProg (.eqRefl p) (.eqRefl W) hIdemL (.eqRefl x₁)).eqTrans
          (pmul_one_left p W x₁ hp2 hx₁W))).eqTrans
          (rmod_low hp2 hD hdW hx₁)))
  have term2 : Γ ⊢[PRAAx] rmod p W d D (pmul p W x₂ (crtIdemRight p N d D V)) ≐ zero :=
    (rmod_congr_arg (pmul_comm p W x₂ _ hp)).eqTrans
      ((red_mul hp2 hD hdW hRde hx₂ hfit2).eqTrans
        ((rmod_congr_arg ((four_congr mulProg (.eqRefl p) (.eqRefl W) hIdemR (.eqRefl x₂)).eqTrans
          (pmul_zero_left p W x₂ hp))).eqTrans
          (rmod_low hp2 hD hdW (zero_lt_pw hp d))))
  exact (proj_widen hp2 hdN hD (polyCRT_lt hp2 hH)).eqSymm.eqTrans
    ((rmod_factor_left hp2 hd1 hN hD hE hH hfact hraw).eqTrans
      ((red_add hp2 hD hdW (lt_of_lt_of_le ht1 (pw_le_pw_exp hp hNNW))
        (lt_of_lt_of_le ht2 (pw_le_pw_exp hp hNNW))).eqTrans
        ((four_congr addProg (.eqRefl p) (.eqRefl W) term1 term2).eqTrans
          (padd_zero_right p W hp hx₁W))))

/-- Projecting `polyCRT x₁ x₂` modulo `(e, E)` recovers `x₂ < p^e`. -/
theorem polyCRT_right {p N H d e D E U V x₁ x₂ : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (he1 : Γ ⊢[PRAAx] le one e)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (hU : Γ ⊢[PRAAx] lt U (pw p d)) (hV : Γ ⊢[PRAAx] lt V (pw p e))
    (hbez : Γ ⊢[PRAAx] padd p (WordField.width N)
      (crtIdemLeft p N e E U) (crtIdemRight p N d D V) ≐ one)
    (hx₁ : Γ ⊢[PRAAx] lt x₁ (pw p d)) (hx₂ : Γ ⊢[PRAAx] lt x₂ (pw p e)) :
    Γ ⊢[PRAAx] rmod p N e E (polyCRT p N H d e D E U V x₁ x₂) ≐ x₂ := by
  have hp := le_trans Common.one_le_two hp2
  have hswap : Γ ⊢[PRAAx] polyCRT p N H d e D E U V x₁ x₂ ≐
      polyCRT p N H e d E D V U x₂ x₁ :=
    rmod_congr_arg (padd_comm p (WordField.width N) hp _ _)
  exact (rmod_congr_arg hswap).eqTrans
    (polyCRT_left hp2 he1 (hN.eqTrans (add_comm d e)) hE hD hH
      (factor_comm hp2 hfact) hV hU ((padd_comm p (WordField.width N) hp _ _).eqTrans hbez)
      hx₂ hx₁)

private theorem crt_component_reduce {p N H d e D E U x : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (_hd1 : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (hU : Γ ⊢[PRAAx] lt U (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p N)) :
    Γ ⊢[PRAAx] rmod p (WordField.width N) N H (pmul p (WordField.width N) x (crtIdemLeft p N e E U)) ≐
      rmod p (WordField.width N) N H
        (pmul p (WordField.width N) (rmod p N d D x) (crtIdemLeft p N e E U)) := by
  let W := WordField.width N
  have hp := le_trans Common.one_le_two hp2
  have hdN := le_left_of_eq_add hN
  have hNW : Γ ⊢[PRAAx] le N W := WordField.fits N
  have hdW : Γ ⊢[PRAAx] le d W := le_trans hdN hNW
  have hxW := lt_of_lt_of_le hx (pw_le_pw_exp hp hNW)
  have hxde : Γ ⊢[PRAAx] lt x (pw p (d + e)) :=
    lt_congr (.eqRefl x) (congrAp2 powF hN (.eqRefl p)) hx
  have hdeW : Γ ⊢[PRAAx] le (d + e) W := le_congr hN (.eqRefl W) hNW
  let Q₁ := qmod p W d D x
  have hQ₁ : Γ ⊢[PRAAx] lt Q₁ (pw p e) := qmod_small hp2 hD hdW hdeW hxde
  have hedN : Γ ⊢[PRAAx] e + d ≐ N := (add_comm e d).eqTrans hN.eqSymm
  have hQU_fit : Γ ⊢[PRAAx] le (e + d) W := le_congr hedN.eqSymm (.eqRefl W) hNW
  have hQU : Γ ⊢[PRAAx] lt (pmul p W Q₁ U) (pw p (e + d)) := pmul_low hp hQ₁ hU hQU_fit
  have hQU_sub : Γ ⊢[PRAAx] le (N + (e + d)) W :=
    le_congr (congrAdd (.eqRefl N) hedN.eqSymm) (.eqRefl W) (width_double_le N)
  have hQU_mon : Γ ⊢[PRAAx] lt (pmul p W Q₁ U) (pw p (monus W N)) :=
    lt_of_lt_of_le hQU (pw_le_pw_exp hp (le_sub_width hQU_sub))
  have hfactW := factor_at_width hp2 hN hD hE hfact
  have hrearrange : Γ ⊢[PRAAx]
      pmul p W (pmul p W Q₁ (fullWord p d D)) (pmul p W U (fullWord p e E)) ≐
      pmul p W (pmul p W Q₁ U) (fullWord p N H) := by
    have a1 := pmul_assoc p W (pmul p W Q₁ (fullWord p d D)) U (fullWord p e E) hp
    have a2 := pmul_right_comm p W hp Q₁ (fullWord p d D) U
    have a3 := pmul_assoc p W (pmul p W Q₁ U) (fullWord p d D) (fullWord p e E) hp
    exact a1.eqSymm.eqTrans
      ((four_congr mulProg (.eqRefl p) (.eqRefl W) a2 (.eqRefl _)).eqTrans
        (a3.eqTrans (four_congr mulProg (.eqRefl p) (.eqRefl W) (.eqRefl _) hfactW)))
  have hsplit := msplit hp2 hD hdW x hxW
  have hexpand : Γ ⊢[PRAAx] pmul p W x (crtIdemLeft p N e E U) ≐
      padd p W (pmul p W (rmod p W d D x) (crtIdemLeft p N e E U))
        (pmul p W (pmul p W Q₁ U) (fullWord p N H)) :=
    (four_congr mulProg (.eqRefl p) (.eqRefl W) hsplit.eqSymm (.eqRefl _)).eqTrans
      ((pmul_add_left p W hp _ _ _).eqTrans
        (four_congr addProg (.eqRefl p) (.eqRefl W) (.eqRefl _) hrearrange))
  exact (rmod_congr_arg hexpand).eqTrans
    ((red_add hp2 hH hNW (pmul_lt p W _ _ hp) (pmul_lt p W _ _ hp)).eqTrans
      ((four_congr addProg (.eqRefl p) (.eqRefl W)
        (rmod_congr_arg (four_congr mulProg (.eqRefl p) (.eqRefl W)
          (proj_widen hp2 hdN hD hx) (.eqRefl _)))
        (red_mul_zero hp2 hH hNW hQU_mon)).eqTrans
        (padd_zero_right p W hp (rmod_ltN hp2 hH hNW _ (pmul_lt p W _ _ hp)))))

/-- Reconstructing from the two factor residues recovers any canonical word `x < p^N`. -/
theorem polyCRT_proj {p N H d e D E U V x : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d) (he1 : Γ ⊢[PRAAx] le one e)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (hU : Γ ⊢[PRAAx] lt U (pw p d)) (hV : Γ ⊢[PRAAx] lt V (pw p e))
    (hbez : Γ ⊢[PRAAx] padd p (WordField.width N)
      (crtIdemLeft p N e E U) (crtIdemRight p N d D V) ≐ one)
    (hx : Γ ⊢[PRAAx] lt x (pw p N)) :
    Γ ⊢[PRAAx] polyCRT p N H d e D E U V (rmod p N d D x) (rmod p N e E x) ≐ x := by
  let W := WordField.width N
  have hp := le_trans Common.one_le_two hp2
  have hNW : Γ ⊢[PRAAx] le N W := WordField.fits N
  have hxW := lt_of_lt_of_le hx (pw_le_pw_exp hp hNW)
  have hx_split : Γ ⊢[PRAAx] padd p W
      (pmul p W x (crtIdemLeft p N e E U)) (pmul p W x (crtIdemRight p N d D V)) ≐ x :=
    (pmul_add_right p W x _ _ hp).eqSymm.eqTrans
      ((four_congr mulProg (.eqRefl p) (.eqRefl W) (.eqRefl x) hbez).eqTrans
        ((pmul_comm p W x one hp).eqTrans (pmul_one_left p W x hp2 hxW)))
  have cL := crt_component_reduce hp2 hd1 hN hD hE hH hfact hU hx
  have cR : Γ ⊢[PRAAx] rmod p W N H (pmul p W x (crtIdemRight p N d D V)) ≐
      rmod p W N H (pmul p W (rmod p N e E x) (crtIdemRight p N d D V)) :=
    crt_component_reduce hp2 he1 (hN.eqTrans (add_comm d e)) hE hD hH
      (factor_comm hp2 hfact) hV hx
  exact (red_add hp2 hH hNW (pmul_lt p W _ _ hp) (pmul_lt p W _ _ hp)).eqTrans
    ((four_congr addProg (.eqRefl p) (.eqRefl W) cL.eqSymm cR.eqSymm).eqTrans
      ((red_add hp2 hH hNW (pmul_lt p W _ _ hp) (pmul_lt p W _ _ hp)).eqSymm.eqTrans
        ((rmod_congr_arg hx_split).eqTrans (rmod_low hp2 hH hNW hx))))

/-! ## Multiplicativity of unit testing and unit counts -/

/-- Under `polyCRT`, invertibility modulo `(N, H)` factors into the product of the
invertibility bits modulo `(d, D)` and `(e, E)`. -/
theorem hasInverse_polyCRT {p N H d e D E U V x₁ x₂ : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d) (he1 : Γ ⊢[PRAAx] le one e)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (hU : Γ ⊢[PRAAx] lt U (pw p d)) (hV : Γ ⊢[PRAAx] lt V (pw p e))
    (hbez : Γ ⊢[PRAAx] padd p (WordField.width N)
      (crtIdemLeft p N e E U) (crtIdemRight p N d D V) ≐ one)
    (hx₁ : Γ ⊢[PRAAx] lt x₁ (pw p d)) (hx₂ : Γ ⊢[PRAAx] lt x₂ (pw p e)) :
    Γ ⊢[PRAAx] inst2 hasInverse (polyCRT p N H d e D E U V x₁ x₂) (parameters p N H) ≐
      inst2 hasInverse x₁ (parameters p d D) * inst2 hasInverse x₂ (parameters p e E) := by
  let x := polyCRT p N H d e D E U V x₁ x₂
  have hdN := le_left_of_eq_add hN
  have heN := le_right_of_eq_add hN
  have hN1 := le_trans hd1 hdN
  have hx : Γ ⊢[PRAAx] lt x (pw p N) := polyCRT_lt hp2 hH
  have hπ₁x := polyCRT_left hp2 hd1 hN hD hE hH hfact hU hV hbez hx₁ hx₂
  have hπ₂x := polyCRT_right hp2 he1 hN hD hE hH hfact hU hV hbez hx₁ hx₂
  have h_fwd : (inst2 hasInverse x (parameters p N H) ≐ one) :: Γ ⊢[PRAAx]
      (inst2 hasInverse x₁ (parameters p d D) ≐ one) ⋏
      (inst2 hasInverse x₂ (parameters p e E) ≐ one) := by
    have hw := mul_inv_of_unit (Prf.hyp0 : (inst2 hasInverse x (parameters p N H) ≐ one) :: Γ ⊢[PRAAx] _)
    let y := QuotientUnits.inverseWitness p N H x
    have hy : _ ⊢[PRAAx] lt y (pw p N) := hw.andE₁
    have hxy : _ ⊢[PRAAx] WordField.mul p N H x y ≐ one := hw.andE₂
    have hy₁ : _ ⊢[PRAAx] lt (rmod p N d D y) (pw p d) := rmod_lt hp2.wk hD.wk hdN.wk y hy
    have hy₂ : _ ⊢[PRAAx] lt (rmod p N e E y) (pw p e) := rmod_lt hp2.wk hE.wk heN.wk y hy
    have hm₁ : _ ⊢[PRAAx] WordField.mul p d D x₁ (rmod p N d D y) ≐ one :=
      (rmod_congr_arg (four_congr mulProg (.eqRefl p) (.eqRefl _) hπ₁x.wk.eqSymm (.eqRefl _))).eqTrans
        ((proj_mul_left hp2.wk hd1.wk hN.wk hD.wk hE.wk hH.wk hfact.wk hx.wk hy).eqSymm.eqTrans
          ((rmod_congr_arg hxy).eqTrans (proj_one hp2.wk hd1.wk hdN.wk hD.wk)))
    have hm₂ : _ ⊢[PRAAx] WordField.mul p e E x₂ (rmod p N e E y) ≐ one :=
      (rmod_congr_arg (four_congr mulProg (.eqRefl p) (.eqRefl _) hπ₂x.wk.eqSymm (.eqRefl _))).eqTrans
        ((proj_mul_right hp2.wk he1.wk hN.wk hD.wk hE.wk hH.wk hfact.wk hx.wk hy).eqSymm.eqTrans
          ((rmod_congr_arg hxy).eqTrans (proj_one hp2.wk he1.wk heN.wk hE.wk)))
    exact .andI (unit_of_mul_one hy₁ hm₁) (unit_of_mul_one hy₂ hm₂)
  ipra_cases (hasInverse_cases p d D x₁) as [hz1, ho1] with
    [hp2, hd1, he1, hN, hN1, hdN, heN, hD, hE, hH, hfact, hU, hV, hbez, hx₁, hx₂, hx, hπ₁x, hπ₂x,
     h_fwd' := Prf.impI h_fwd]
  · ipra_cases (hasInverse_cases p N H x) as [hz, ho] with [hz1, h_fwd']
    · exact hz.eqTrans ((congrMul hz1 (.eqRefl _)).eqTrans (zero_mul _)).eqSymm
    · exact .botE _ (one_ne_zero _ ((h_fwd'.impE ho).andE₁.eqSymm.eqTrans hz1))
  · ipra_cases (hasInverse_cases p e E x₂) as [hz2, ho2] with
      [hp2, hd1, he1, hN, hN1, hdN, heN, hD, hE, hH, hfact, hU, hV, hbez, hx₁, hx₂, hx, hπ₁x, hπ₂x,
       ho1, h_fwd']
    · ipra_cases (hasInverse_cases p N H x) as [hz, ho] with [hz2, h_fwd']
      · exact hz.eqTrans ((congrMul (.eqRefl _) hz2).eqTrans (mul_zero _)).eqSymm
      · exact .botE _ (one_ne_zero _ ((h_fwd'.impE ho).andE₂.eqSymm.eqTrans hz2))
    · have hw1 := mul_inv_of_unit ho1
      have hw2 := mul_inv_of_unit ho2
      let y₁ := QuotientUnits.inverseWitness p d D x₁
      let y₂ := QuotientUnits.inverseWitness p e E x₂
      let y := polyCRT p N H d e D E U V y₁ y₂
      have hy : _ ⊢[PRAAx] lt y (pw p N) := polyCRT_lt hp2 hH
      have hπ₁y := polyCRT_left hp2 hd1 hN hD hE hH hfact hU hV hbez hw1.andE₁ hw2.andE₁
      have hπ₂y := polyCRT_right hp2 he1 hN hD hE hH hfact hU hV hbez hw1.andE₁ hw2.andE₁
      let z := WordField.mul p N H x y
      have hz_lt : _ ⊢[PRAAx] lt z (pw p N) :=
        rmod_lt hp2 hH (WordField.fits N) _ (pmul_lt p _ x y (le_trans Common.one_le_two hp2))
      have honeN : _ ⊢[PRAAx] lt one (pw p N) := lt_of_lt_of_le hp2 (le_base_pw hN1)
      have hz1_eq : _ ⊢[PRAAx] rmod p N d D z ≐ rmod p N d D one :=
        (proj_mul_left hp2 hd1 hN hD hE hH hfact hx hy).eqTrans
          ((rmod_congr_arg (four_congr mulProg (.eqRefl p) (.eqRefl _) hπ₁x hπ₁y)).eqTrans
            (hw1.andE₂.eqTrans (proj_one hp2 hd1 hdN hD).eqSymm))
      have hz2_eq : _ ⊢[PRAAx] rmod p N e E z ≐ rmod p N e E one :=
        (proj_mul_right hp2 he1 hN hD hE hH hfact hx hy).eqTrans
          ((rmod_congr_arg (four_congr mulProg (.eqRefl p) (.eqRefl _) hπ₂x hπ₂y)).eqTrans
            (hw2.andE₂.eqTrans (proj_one hp2 he1 heN hE).eqSymm))
      have hcongr_crt : _ ⊢[PRAAx]
          polyCRT p N H d e D E U V (rmod p N d D z) (rmod p N e E z) ≐
          polyCRT p N H d e D E U V (rmod p N d D one) (rmod p N e E one) :=
        rmod_congr_arg (four_congr addProg (.eqRefl p) (.eqRefl _)
          (four_congr mulProg (.eqRefl p) (.eqRefl _) hz1_eq (.eqRefl _))
          (four_congr mulProg (.eqRefl p) (.eqRefl _) hz2_eq (.eqRefl _)))
      have hz_one : _ ⊢[PRAAx] z ≐ one :=
        (polyCRT_proj hp2 hd1 he1 hN hD hE hH hfact hU hV hbez hz_lt).eqSymm.eqTrans
          (hcongr_crt.eqTrans (polyCRT_proj hp2 hd1 he1 hN hD hE hH hfact hU hV hbez honeN))
      have hu : _ ⊢[PRAAx] inst2 hasInverse x (parameters p N H) ≐ one :=
        unit_of_mul_one hy hz_one
      exact hu.eqTrans ((congrMul ho1 ho2).eqTrans (one_mul one)).eqSymm

/-! ## Reindexing and factoring the unit count across `[0, p^d) × [0, p^e)` -/

private def crtPack (p N H d e D E U V : PTm n) : PTm n :=
  pairT (pairT p (pairT N H))
    (pairT (pairT d D) (pairT (pairT e E) (pairT U V)))

ipra_subst crtPack

private def fwdCRT : PTm 2 :=
  let z := var 1
  let pNH := fstT z
  let p := fstT pNH
  let N := fstT (sndT pNH)
  let H := sndT (sndT pNH)
  let rest := sndT z
  let d := fstT (fstT rest)
  let D := sndT (fstT rest)
  let e := fstT (fstT (sndT rest))
  let E := sndT (fstT (sndT rest))
  let U := fstT (sndT (sndT rest))
  let V := sndT (sndT (sndT rest))
  let M₂ := pw p e
  polyCRT p N H d e D E U V (quo (var 0) M₂) (rem (var 0) M₂)

private def rmodWrap (p N d D A : PTm n) : PTm n := rmod p N d D A

private theorem subst_rmodWrap {m : ℕ} (σ : Fin n → PTm m) (p N d D A : PTm n) :
    Syn.subst σ (rmodWrap p N d D A) =
      rmodWrap (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ d) (Syn.subst σ D) (Syn.subst σ A) := by
  simp only [rmodWrap, subst_rmod]

private def invCRT : PTm 2 :=
  let z := var 1
  let pNH := fstT z
  let p := fstT pNH
  let N := fstT (sndT pNH)
  let rest := sndT z
  let d := fstT (fstT rest)
  let D := sndT (fstT rest)
  let e := fstT (fstT (sndT rest))
  let E := sndT (fstT (sndT rest))
  rmodWrap p N d D (var 0) * pw p e + rmodWrap p N e E (var 0)

private theorem fwdCRT_at (p N H d e D E U V k : PTm n) :
    Γ ⊢[PRAAx] inst2 fwdCRT k (crtPack p N H d e D E U V) ≐
      polyCRT p N H d e D E U V (quo k (pw p e)) (rem k (pw p e)) := by
  ipra_eval [fwdCRT, crtPack, subst_polyCRT]

private theorem invCRT_at (p N H d e D E U V x : PTm n) :
    Γ ⊢[PRAAx] inst2 invCRT x (crtPack p N H d e D E U V) ≐
      rmod p N d D x * pw p e + rmod p N e E x := by
  change Γ ⊢[PRAAx] inst2 invCRT x (crtPack p N H d e D E U V) ≐
    rmodWrap p N d D x * pw p e + rmodWrap p N e E x
  ipra_eval [invCRT, crtPack, subst_rmodWrap]

private theorem quo_lt_of_lt_mul {k M₁ M₂ c : PTm n}
    (hM₂ : Γ ⊢[PRAAx] M₂ ≐ succ c) (hk : Γ ⊢[PRAAx] lt k (M₁ * M₂)) :
    Γ ⊢[PRAAx] lt (quo k M₂) M₁ := by
  ipra_cases (lt_or_le (quo k M₂) M₁) as [hlt, hge] with [hM₂, hk]
  · exact hlt
  · have hmul : _ ⊢[PRAAx] le (M₁ * M₂) (M₂ * quo k M₂) :=
      le_congr (mul_comm M₂ M₁) (.eqRefl _) (Common.mul_le_mul (le_refl M₂) hge)
    have hdiv := (div_mod_at (x := k) hM₂).andE₁
    have hle : _ ⊢[PRAAx] le (M₁ * M₂) k :=
      le_congr (.eqRefl _) hdiv.eqSymm
        (le_trans hmul (le_add_right (M₂ * quo k M₂) (rem k M₂)))
    exact le_lt_absurd _ hle hk

private def prodUnitB : PTm 3 :=
  inst2 (sgB hasInverse) (var 0) (fstT (var 2)) *
    inst2 (sgB hasInverse) (var 1) (sndT (var 2))

private theorem prodUnitB_at (i j z₁ z₂ : PTm n) :
    Γ ⊢[PRAAx] inst3 prodUnitB i j (pairT z₁ z₂) ≐
      inst2 (sgB hasInverse) i z₁ * inst2 (sgB hasInverse) j z₂ := by
  have e : inst3 prodUnitB i j (pairT z₁ z₂) =
      inst2 (sgB hasInverse) i (fstT (pairT z₁ z₂)) *
        inst2 (sgB hasInverse) j (sndT (pairT z₁ z₂)) := by
    simp only [prodUnitB, inst3, PTm.subst_mul, subst_inst2, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, subst_fstT, subst_sndT]
  rw [e]
  exact congrMul (congrInst2 (sgB hasInverse) (.eqRefl i) (fst_pair z₁ z₂))
    (congrInst2 (sgB hasInverse) (.eqRefl j) (snd_pair z₁ z₂))

private def mulRightB (F : PTm 2) : PTm 2 :=
  inst2 F (var 0) (fstT (var 1)) * sndT (var 1)

private theorem mulRightB_at (F : PTm 2) (i x c : PTm n) :
    Γ ⊢[PRAAx] inst2 (mulRightB F) i (pairT x c) ≐ inst2 F i x * c := by
  have e : inst2 (mulRightB F) i (pairT x c) =
      inst2 F i (fstT (pairT x c)) * sndT (pairT x c) := by
    simp only [mulRightB, inst2, PTm.subst_mul, Syn.subst_subst]
    congr 1
    · congr 1; funext j; fin_cases j <;> simp
    · simp
  rw [e]
  exact congrMul (congrInst2 F (.eqRefl i) (fst_pair x c)) (snd_pair x c)

private abbrev sumMulRightF (F : PTm 2) : Fm PTm 3 :=
  ap2 (sumF (mulRightB F)) (var 0) (pairT (var 1) (var 2)) ≐
    ap2 (sumF F) (var 0) (var 1) * var 2

private theorem sum_mul_right₀ (F : PTm 2) : ([] : List (Fm PTm 3)) ⊢[PRAAx] sumMulRightF F := by
  ipra_ind [subst_ap2, subst_pairT, PTm.subst_mul]
  · exact (sum_zero _ _).eqTrans ((congrMul (sum_zero F _) (.eqRefl _)).eqTrans (zero_mul _)).eqSymm
  · refine (sum_succ' (mulRightB F) (var 0) (pairT (var 1) (var 2))).eqTrans ?_
    refine (congrAdd Prf.hyp0 (mulRightB_at F (var 0) (var 1) (var 2))).eqTrans ?_
    refine .eqTrans ?_ (congrMul (sum_succ' F (var 0) (var 1)).eqSymm (.eqRefl (var 2)))
    ipra_ring

private theorem sum_mul_right (F : PTm 2) (M x c : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (mulRightB F)) M (pairT x c) ≐ ap2 (sumF F) M x * c := by
  have h := inst (Γ := Γ) (sum_mul_right₀ F) (![M, x, c] : Fin 3 → PTm n)
  simpa only [sumMulRightF, Fm.subst_eq, subst_ap2, subst_pairT, PTm.subst_mul, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] using h

private def mulLeftB (F : PTm 2) : PTm 2 :=
  fstT (var 1) * inst2 F (var 0) (sndT (var 1))

private theorem mulLeftB_at (F : PTm 2) (j c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (mulLeftB F) j (pairT c x) ≐ c * inst2 F j x := by
  have e : inst2 (mulLeftB F) j (pairT c x) =
      fstT (pairT c x) * inst2 F j (sndT (pairT c x)) := by
    simp only [mulLeftB, inst2, PTm.subst_mul, Syn.subst_subst]
    congr 1
    · simp
    · congr 1; funext i; fin_cases i <;> simp
  rw [e]
  exact congrMul (fst_pair c x) (congrInst2 F (.eqRefl j) (snd_pair c x))

private theorem sum_mul_left (F : PTm 2) (M c x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (mulLeftB F)) M (pairT c x) ≐ c * ap2 (sumF F) M x := by
  refine (sum_congr_bounded (mulLeftB F) (mulRightB F) (pairT c x) (pairT x c) M ?_).eqTrans
    ((sum_mul_right F M x c).eqTrans (mul_comm _ c))
  ipra_enter [_hj] using [subst_pairT]
  exact (mulLeftB_at F _ _ _).eqTrans ((mul_comm _ _).eqTrans (mulRightB_at F _ _ _).eqSymm)

/-- Multiplicativity of quotient unit counts across a coprime monic factorization
`(N, H) = (d, D) · (e, E)` given Bézout multipliers `U < p^d`, `V < p^e`. -/
theorem units_coprime_product {p N H d e D E U V : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d) (he1 : Γ ⊢[PRAAx] le one e)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (hU : Γ ⊢[PRAAx] lt U (pw p d)) (hV : Γ ⊢[PRAAx] lt V (pw p e))
    (hbez : Γ ⊢[PRAAx] padd p (WordField.width N)
      (crtIdemLeft p N e E U) (crtIdemRight p N d D V) ≐ one) :
    Γ ⊢[PRAAx] units p N H ≐ units p d D * units p e E := by
  have hp := le_trans Common.one_le_two hp2
  have hM₂_pos : Γ ⊢[PRAAx] pw p e ≐ succ (pred (pw p e)) :=
    Common.pos_of_one_le (pw_one_le hp e)
  have hpwN : Γ ⊢[PRAAx] pw p N ≐ pw p d * pw p e :=
    (congrAp2 powF hN (.eqRefl p)).eqTrans (pw_add p d e)
  have hfact_sh : Γ.map Fm.shift ⊢[PRAAx]
      pmul (Syn.shift p) (succ (Syn.shift N))
        (fullWord (Syn.shift p) (Syn.shift d) (Syn.shift D))
        (fullWord (Syn.shift p) (Syn.shift e) (Syn.shift E)) ≐
      fullWord (Syn.shift p) (Syn.shift N) (Syn.shift H) := by
    have hs := Order.shift_eq hfact
    rwa [shf_pmul, shift_succ'', shf_fullWord, shf_fullWord, shf_fullWord] at hs
  have hbez_sh : Γ.map Fm.shift ⊢[PRAAx]
      padd (Syn.shift p) (WordField.width (Syn.shift N))
        (crtIdemLeft (Syn.shift p) (Syn.shift N) (Syn.shift e) (Syn.shift E) (Syn.shift U))
        (crtIdemRight (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift D) (Syn.shift V)) ≐
      one := by
    have hs := Order.shift_eq hbez
    rw [shf_padd] at hs
    simpa only [Syn.shift, WordField.subst_width, subst_crtIdemLeft, subst_crtIdemRight,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hs
  have hperm : Γ ⊢[PRAAx] boundedLeftInverse fwdCRT invCRT (pw p d * pw p e)
      (crtPack p N H d e D E U V) := by
    unfold boundedLeftInverse
    ipra_enter [hk] with
      [hp2, hd1, he1, hN, hD, hE, hH, hU, hV, hpwN]
      using [subst_crtPack, pw, subst_ap2, PTm.subst_mul]
    ipra_scope k sh Δ shifting [p, N, H, d, e, D, E, U, V]
    have hfact' : Δ ⊢[PRAAx] pmul p' (succ N') (fullWord p' d' D') (fullWord p' e' E') ≐
        fullWord p' N' H' := hfact_sh.wk
    have hbez' : Δ ⊢[PRAAx] padd p' (WordField.width N')
        (crtIdemLeft p' N' e' E' U') (crtIdemRight p' N' d' D' V') ≐ one := hbez_sh.wk
    have hM₂_pos' : Δ ⊢[PRAAx] pw p' e' ≐ succ (pred (pw p' e')) :=
      Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp2) e')
    have hx₁ : Δ ⊢[PRAAx] lt (quo k (pw p' e')) (pw p' d') := quo_lt_of_lt_mul hM₂_pos' hk
    have hdiv := div_mod_at (x := k) hM₂_pos'
    have hx₂ : Δ ⊢[PRAAx] lt (rem k (pw p' e')) (pw p' e') := hdiv.andE₂
    have hfwd := fwdCRT_at (Γ := Δ) p' N' H' d' e' D' E' U' V' k
    have hbound : Δ ⊢[PRAAx] lt (inst2 fwdCRT k (crtPack p' N' H' d' e' D' E' U' V'))
        (pw p' d' * pw p' e') :=
      lt_congr hfwd.eqSymm hpwN (polyCRT_lt hp2 hH)
    have hinv_eval := (congrInst2 invCRT hfwd (.eqRefl _)).eqTrans
      (invCRT_at p' N' H' d' e' D' E' U' V'
        (polyCRT p' N' H' d' e' D' E' U' V' (quo k (pw p' e')) (rem k (pw p' e'))))
    have hπ₁ := polyCRT_left hp2 hd1 hN hD hE hH hfact' hU hV hbez' hx₁ hx₂
    have hπ₂ := polyCRT_right hp2 he1 hN hD hE hH hfact' hU hV hbez' hx₁ hx₂
    have hrec : Δ ⊢[PRAAx]
        inst2 invCRT (inst2 fwdCRT k (crtPack p' N' H' d' e' D' E' U' V'))
          (crtPack p' N' H' d' e' D' E' U' V') ≐ k :=
      hinv_eval.eqTrans
        ((congrAdd (congrMul hπ₁ (.eqRefl _)) hπ₂).eqTrans
          ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans hdiv.andE₁.eqSymm))
    exact .andI hbound hrec
  have hreindex : Γ ⊢[PRAAx]
      ap2 (sumF (flatB prodUnitB)) (pw p d * pw p e)
        (pairT (pw p e) (pairT (parameters p d D) (parameters p e E))) ≐
      ap2 (sumF (sgB hasInverse)) (pw p d * pw p e) (parameters p N H) := by
    refine reindex_eq (flatB prodUnitB) (sgB hasInverse) fwdCRT invCRT
      (pw p d * pw p e) (pairT (pw p e) (pairT (parameters p d D) (parameters p e E)))
      (parameters p N H) (crtPack p N H d e D E U V) hperm ?_
    ipra_enter [hk] with
      [hp2, hd1, he1, hN, hD, hE, hH, hU, hV]
      using [subst_crtPack, subst_parameters, pw, subst_ap2, PTm.subst_mul]
    ipra_scope k sh Δ shifting [p, N, H, d, e, D, E, U, V]
    have hfact' : Δ ⊢[PRAAx] pmul p' (succ N') (fullWord p' d' D') (fullWord p' e' E') ≐
        fullWord p' N' H' := hfact_sh.wk
    have hbez' : Δ ⊢[PRAAx] padd p' (WordField.width N')
        (crtIdemLeft p' N' e' E' U') (crtIdemRight p' N' d' D' V') ≐ one := hbez_sh.wk
    have hM₂_pos' : Δ ⊢[PRAAx] pw p' e' ≐ succ (pred (pw p' e')) :=
      Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp2) e')
    have hx₁ : Δ ⊢[PRAAx] lt (quo k (pw p' e')) (pw p' d') := quo_lt_of_lt_mul hM₂_pos' hk
    have hx₂ : Δ ⊢[PRAAx] lt (rem k (pw p' e')) (pw p' e') := (div_mod_at (x := k) hM₂_pos').andE₂
    have hlhs : Δ ⊢[PRAAx]
        inst2 (flatB prodUnitB) k
          (pairT (pw p' e') (pairT (parameters p' d' D') (parameters p' e' E'))) ≐
        inst2 hasInverse (quo k (pw p' e')) (parameters p' d' D') *
          inst2 hasInverse (rem k (pw p' e')) (parameters p' e' E') := by
      refine (flat_at prodUnitB k (pw p' e') _).eqTrans
        ((prodUnitB_at _ _ _ _).eqTrans ?_)
      rw [inst2_sgB, inst2_sgB]
      exact congrMul (sg_hasInverse_eq p' d' D' _) (sg_hasInverse_eq p' e' E' _)
    have hrhs : Δ ⊢[PRAAx]
        inst2 (sgB hasInverse) (inst2 fwdCRT k (crtPack p' N' H' d' e' D' E' U' V'))
          (parameters p' N' H') ≐
        inst2 hasInverse (quo k (pw p' e')) (parameters p' d' D') *
          inst2 hasInverse (rem k (pw p' e')) (parameters p' e' E') := by
      refine (congrInst2 (sgB hasInverse) (fwdCRT_at p' N' H' d' e' D' E' U' V' k)
        (.eqRefl _)).eqTrans ?_
      rw [inst2_sgB]
      exact (sg_hasInverse_eq p' N' H' _).eqTrans
        (hasInverse_polyCRT hp2 hd1 he1 hN hD hE hH hfact' hU hV hbez' hx₁ hx₂)
    exact hlhs.eqTrans hrhs.eqSymm
  have hflat : Γ ⊢[PRAAx]
      ap2 (sumF (flatB prodUnitB)) (pw p d * pw p e)
        (pairT (pw p e) (pairT (parameters p d D) (parameters p e E))) ≐
      ap2 (sumF (oB prodUnitB)) (pw p d)
        (pairT (pw p e) (pairT (parameters p d D) (parameters p e E))) :=
    flatten prodUnitB hM₂_pos
  have hfactor : Γ ⊢[PRAAx]
      ap2 (sumF (oB prodUnitB)) (pw p d)
        (pairT (pw p e) (pairT (parameters p d D) (parameters p e E))) ≐
      units p d D * units p e E := by
    refine (sum_congr_bounded (oB prodUnitB) (mulRightB (sgB hasInverse))
      (pairT (pw p e) (pairT (parameters p d D) (parameters p e E)))
      (pairT (parameters p d D) (units p e E)) (pw p d) ?_).eqTrans
      (sum_mul_right (sgB hasInverse) (pw p d) (parameters p d D) (units p e E))
    ipra_enter [_hi] using [subst_pairT, subst_parameters, QuotientUnits.subst_units, pw, subst_ap2]
    ipra_scope i sh Δ shifting [p, d, D, e, E]
    refine (oB_at prodUnitB i (pw p' e')
      (pairT (parameters p' d' D') (parameters p' e' E'))).eqTrans ?_
    refine .eqTrans ?_ (mulRightB_at (sgB hasInverse) i (parameters p' d' D') (units p' e' E')).eqSymm
    refine (sum_congr_bounded (rowB prodUnitB) (mulLeftB (sgB hasInverse))
      (pairT i (pairT (parameters p' d' D') (parameters p' e' E')))
      (pairT (inst2 (sgB hasInverse) i (parameters p' d' D')) (parameters p' e' E'))
      (pw p' e') ?_).eqTrans
      (sum_mul_left (sgB hasInverse) (pw p' e')
        (inst2 (sgB hasInverse) i (parameters p' d' D')) (parameters p' e' E'))
    ipra_enter [_hj] using [subst_pairT]
    rw [inst2_rowB]
    exact ((congrInst3 prodUnitB (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      (prodUnitB_at _ _ _ _)).eqTrans (mulLeftB_at (sgB hasInverse) _ _ _).eqSymm
  unfold units rank
  exact (congrAp2 (sumF (sgB hasInverse)) hpwN (.eqRefl _)).eqTrans
    (hreindex.eqSymm.eqTrans (hflat.eqTrans hfactor))

/-! ## Automatic Bézout peeling of an irreducible coprime factor -/

/-- When `(d, D)` is an irreducible monic polynomial (`WordField.valid p d D`) not dividing
`(e, E)` (`neg (rmod p (succ N) d D (fullWord p e E) ≐ zero)`), the unit count of
`(N, H) = (d, D) · (e, E)` factors as `(p^d − 1) · units p e E`. -/
theorem units_irreducible_factor {p N H d e D E : PTm n}
    (hvalidD : Γ ⊢[PRAAx] WordField.valid p d D)
    (he1 : Γ ⊢[PRAAx] le one e) (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hE : Γ ⊢[PRAAx] lt E (pw p e)) (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (hcop : Γ ⊢[PRAAx] neg (rmod p (succ N) d D (fullWord p e E) ≐ zero)) :
    Γ ⊢[PRAAx] units p N H ≐ monus (pw p d) one * units p e E := by
  let W := WordField.width N
  have hp2 := WordField.base hvalidD
  have hp := WordField.pos hvalidD
  have hpc := hvalidD.andE₁
  have hd1 := hvalidD.andE₂.andE₁
  have hD := hvalidD.andE₂.andE₂.andE₁
  have hirrD : Γ ⊢[PRAAx] le one (app PacketPolynomial.irred (three p d D)) :=
    le_congr (.eqRefl one) hvalidD.andE₂.andE₂.andE₂.eqSymm (le_refl one)
  have hdN := le_left_of_eq_add hN
  have heN := le_right_of_eq_add hN
  have hd_succN : Γ ⊢[PRAAx] le d (succ N) := le_trans hdN (le_succ_self N)
  have he_succN : Γ ⊢[PRAAx] le (succ e) (succ N) := Order.succ_le_succ heN
  have hsuccNW : Γ ⊢[PRAAx] le (succ N) W := width_succ_le N
  have hdW : Γ ⊢[PRAAx] le d W := le_trans hd_succN hsuccNW
  have hEfull_succN : Γ ⊢[PRAAx] lt (fullWord p e E) (pw p (succ N)) :=
    lt_of_lt_of_le (full_lt hp2 hE) (pw_le_pw_exp hp he_succN)
  have hEfull_W : Γ ⊢[PRAAx] lt (fullWord p e E) (pw p W) :=
    lt_of_lt_of_le hEfull_succN (pw_le_pw_exp hp hsuccNW)
  have hres1_eq : Γ ⊢[PRAAx] resA p W d D e E one ≐ rmod p (succ N) d D (fullWord p e E) :=
    (rmod_congr_arg (pmul_one_left p W (fullWord p e E) hp2 hEfull_W)).eqTrans
      (monic_remainder_widen p d D (succ N) W (fullWord p e E) hp2 hD hd_succN hsuccNW hEfull_succN)
  have hinit : Γ ⊢[PRAAx] neg (resA p W d D e E one ≐ zero) :=
    .impI (hcop.wk.impE (hres1_eq.wk.eqSymm.eqTrans Prf.hyp0))
  have hsucc_d_N : Γ ⊢[PRAAx] le (succ d) N :=
    le_congr (succ_eq_add_one d).eqSymm hN.eqSymm (Common.add_le_add (le_refl d) he1)
  have hW_eq : Γ ⊢[PRAAx] (N + N) + succ N ≐ W := by
    dsimp only [W, WordField.width]
    ipra_ring
  have hW_search : Γ ⊢[PRAAx] le (d + succ d + succ e) W :=
    le_congr (.eqRefl _) hW_eq
      (Common.add_le_add (Common.add_le_add hdN hsucc_d_N) he_succN)
  have hinv := residue_inverse_of_initial_residue hp2 hpc hD hE hW_search hd1 hirrD hinit
  let U := bezU p W d D e E
  let V := bezV p W d D e E
  have hU : Γ ⊢[PRAAx] lt U (pw p d) := hinv.andE₁
  have hdeW : Γ ⊢[PRAAx] le (d + e) W := le_congr hN (.eqRefl W) (WordField.fits N)
  have hUE_de : Γ ⊢[PRAAx] lt (pmul p W U (fullWord p e E)) (pw p (d + e)) := by
    have hsum : Γ ⊢[PRAAx] le (d + succ e) (succ (d + e)) := by ipra_le!
    exact pmul_low_of_le_succ hp hU (full_lt hp2 hE) hsum hdeW
  have hV : Γ ⊢[PRAAx] lt V (pw p e) :=
    pneg_low hp (qmod_small hp2 hD hdW hdeW hUE_de) (le_trans heN (WordField.fits N))
  have hA := pmul_lt p W U (fullWord p e E) hp
  have hbez : Γ ⊢[PRAAx] padd p W (crtIdemLeft p N e E U) (crtIdemRight p N d D V) ≐ one :=
    (four_congr addProg (.eqRefl p) (.eqRefl W) (.eqRefl _) (pmul_psmul_left p W hp _ _ _)).eqTrans
      ((sub_of_add hp (rmod_ltN hp2 hD hdW _ hA)
        ((padd_comm p W hp _ _).eqTrans (msplit hp2 hD hdW _ hA))).eqSymm.eqTrans hinv.andE₂)
  exact (units_coprime_product hp2 hd1 he1 hN hD hE hH hfact hU hV hbez).eqTrans
    (congrMul (field_units hvalidD) (.eqRefl _))

#print axioms rmod_factor_left
#print axioms rmod_factor_right
#print axioms proj_widen
#print axioms proj_mul_left
#print axioms proj_mul_right
#print axioms proj_one
#print axioms polyCRT_lt
#print axioms polyCRT_left
#print axioms polyCRT_right
#print axioms polyCRT_proj
#print axioms hasInverse_polyCRT
#print axioms units_coprime_product
#print axioms units_irreducible_factor

end LeanProofs.IPRA.Algebra.PolynomialWords.ChineseRemainder
