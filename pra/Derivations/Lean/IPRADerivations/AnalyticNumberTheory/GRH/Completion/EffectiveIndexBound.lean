import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexScan
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.SourceIndexEffectiveProduct

/-!
# The effective index product is at most two to an explicit number of bits

`SourceIndexEffectiveProduct.effectiveProduct N X d q m f a b dim` is the product over the scan
`p < N + 1 + X` of `p ^ e(p)` on the support of the index loss, with the natural exponent cap
`e(N) = m · f · b · dim` and `e(p) = ⌊f · a · dim · λ(b)² / p⌋` for `p ≠ N`. Here
`λ(x) = ⌊log₂ x⌋ + 1` is `strictBinaryLength x`.

All statements are derivations for arbitrary terms in an arbitrary context.

* `index_product_le_two_pow`: if `N + 1 ≤ 2 ^ K` and `X + 1 ≤ 2 ^ T`, then
  `indexProduct N X d q m U E ≤ 2 ^ (K · E + T · ((T + 1) · U))`. The harmonic sum is bounded by
  `HarmonicUpper.harmonic_upper`.
* `effective_product_le`: without hypotheses,
  `effectiveProduct ≤ 2 ^ bitBudget`, where
  `bitBudget = λ(N) · (m f b dim) + λ(X) · ((λ(X) + 1) · (f a dim λ(b)²))`.
* `effective_product_le_budget`: under the scale guard
  `2 · (λ(N) · (m b) + λ(X) · ((λ(X) + 1) · (a λ(b)²))) ≤ R` and `dim ≤ 2 · dimR`,
  `effectiveProduct ≤ 2 ^ (dimR · (f · R))`.
* `effective_product_pow_le_budget`: the same bound for `t` translates,
  `effectiveProduct ^ t ≤ 2 ^ (t · (dimR · (f · R)))`.

The last two are conditional on exactly the two displayed guards.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexBound

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper (harmonic_upper)
open GaussianRootSchedule (binary_length_correct)
open QuarticTaylorBudgets (strictBinaryLength)
open SourceIndexProduct (levelExponent indexProduct)
open SourceIndexEffectiveProduct (numerator effectiveProduct)
open EffectiveIndexScan (index_product_le)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- With binary bounds `N + 1 ≤ 2 ^ K` and `X + 1 ≤ 2 ^ T` for the level and the cutoff, the source
index product is at most `2 ^ (K · E + T · ((T + 1) · U))`. -/
theorem index_product_le_two_pow (N X d q m U E K T : PTm k)
    (hN : Γ ⊢[PRAAx] le (succ N) (pw two K)) (hX : Γ ⊢[PRAAx] le (succ X) (pw two T)) :
    Γ ⊢[PRAAx] le (indexProduct N X d q m U E) (pw two (K * E + T * (succ T * U))) := by
  have level : Γ ⊢[PRAAx] le (pw (succ N) E) (pw two (K * E)) :=
    le_congr (.eqRefl _) (pw_pow two K E) (pw_le_pw E hN)
  have upper : Γ ⊢[PRAAx] le (S (pw two T) U) (succ T * U) := harmonic_upper T U
  have harmonic : Γ ⊢[PRAAx] le (S X U) (succ T * U) :=
    le_trans (S_mono U (le_trans (le_succ_self X) hX)) upper
  have tail : Γ ⊢[PRAAx] le (pw (succ X) (S X U)) (pw two (T * (succ T * U))) :=
    le_trans (pw_le_pw _ hX)
      (le_congr (pw_pow two T _).eqSymm (.eqRefl _)
        (pw_le_pw_exp Common.one_le_two (mul_le_mul_left T harmonic)))
  exact le_trans (index_product_le N X d q m U E)
    (le_congr (.eqRefl _) (pw_add two _ _).eqSymm (Common.mul_le_mul level tail))

/-- The strict binary length is a strict binary bound: `x + 1 ≤ 2 ^ λ(x)`. -/
theorem succ_le_two_pow_strictBinaryLength (x : PTm k) :
    Γ ⊢[PRAAx] le (succ x) (pw two (strictBinaryLength x)) := by
  have found : Γ ⊢[PRAAx] le (two + monus x (succ zero)) (pw two (strictBinaryLength x)) :=
    (binary_length_correct (two + monus x (succ zero))).andE₁
  refine le_trans ?_ found
  refine .orE (zero_or_succ x) ?_ ?_
  · exact le_congr (congrSucc Prf.hyp0).eqSymm (.eqRefl _)
      (le_trans Common.one_le_two (le_add_right two _))
  · have reduced : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] monus x (succ zero) ≐ pred x :=
      (congrMonus Prf.hyp0 (.eqRefl _)).eqTrans
        ((succ_monus_succ (pred x) zero).eqTrans (monus_zero _))
    have value : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] succ x ≐ two + monus x (succ zero) :=
      (congrSucc Prf.hyp0).eqTrans (.eqTrans (by ipra_ring) (congrAdd (.eqRefl two) reduced.eqSymm))
    exact le_congr (.eqRefl _) value (le_refl _)

/-- The number of bits of the effective index product:
`λ(N) · (m f b dim) + λ(X) · ((λ(X) + 1) · (f a dim λ(b)²))`. -/
def bitBudget (N X m f a b dim : PTm k) : PTm k :=
  strictBinaryLength N * levelExponent m f b dim +
    strictBinaryLength X * (succ (strictBinaryLength X) * numerator f a b dim)

/-- The effective index product is at most two to its number of bits. -/
theorem effective_product_le (N X d q m f a b dim : PTm k) :
    Γ ⊢[PRAAx] le (effectiveProduct N X d q m f a b dim) (pw two (bitBudget N X m f a b dim)) := by
  unfold effectiveProduct bitBudget
  exact index_product_le_two_pow N X d q m _ _ _ _
    (succ_le_two_pow_strictBinaryLength N) (succ_le_two_pow_strictBinaryLength X)

/-- The part of the number of bits that does not depend on the field degree `f` and on the source
dimension: `λ(N) · (m b) + λ(X) · ((λ(X) + 1) · (a λ(b)²))`. -/
def scaleCost (N X m a b : PTm k) : PTm k :=
  strictBinaryLength N * (m * b) +
    strictBinaryLength X * (succ (strictBinaryLength X) * (a * pw (strictBinaryLength b) two))

/-- The number of bits factors through the field degree and the source dimension. -/
theorem bitBudget_eq (N X m f a b dim : PTm k) :
    Γ ⊢[PRAAx] bitBudget N X m f a b dim ≐ f * scaleCost N X m a b * dim := by
  unfold bitBudget scaleCost levelExponent numerator
  ipra_ring

/-- Under the scale guard `2 · scaleCost ≤ R` and the dimension guard `dim ≤ 2 · dimR`, the
effective index product is at most `2 ^ (dimR · (f · R))`. This is the cleared form of the bound of
its logarithm by the error budget `f · R` per ramified source dimension. -/
theorem effective_product_le_budget (N X d q m f a b dim dimR R : PTm k)
    (scale : Γ ⊢[PRAAx] le (two * scaleCost N X m a b) R)
    (hdim : Γ ⊢[PRAAx] le dim (two * dimR)) :
    Γ ⊢[PRAAx] le (effectiveProduct N X d q m f a b dim) (pw two (dimR * (f * R))) := by
  let W := scaleCost N X m a b
  have widen : Γ ⊢[PRAAx] le (f * W * dim) (f * W * (two * dimR)) := mul_le_mul_left (f * W) hdim
  have pay : Γ ⊢[PRAAx] le (dimR * f * (two * W)) (dimR * f * R) := mul_le_mul_left (dimR * f) scale
  have bits : Γ ⊢[PRAAx] le (bitBudget N X m f a b dim) (dimR * (f * R)) :=
    le_congr (bitBudget_eq N X m f a b dim).eqSymm (by ipra_ring)
      (le_trans widen (le_congr (by ipra_ring) (.eqRefl _) pay))
  exact le_trans (effective_product_le N X d q m f a b dim)
    (pw_le_pw_exp Common.one_le_two bits)

/-- The effective index product for `t` translates is at most `2 ^ (t · (dimR · (f · R)))`, under
the same two guards. -/
theorem effective_product_pow_le_budget (N X d q m f a b dim dimR R t : PTm k)
    (scale : Γ ⊢[PRAAx] le (two * scaleCost N X m a b) R)
    (hdim : Γ ⊢[PRAAx] le dim (two * dimR)) :
    Γ ⊢[PRAAx] le (pw (effectiveProduct N X d q m f a b dim) t) (pw two (t * (dimR * (f * R)))) :=
  le_congr (.eqRefl _)
    ((pw_pow two _ t).eqTrans (congrAp2 powF (mul_comm _ _) (.eqRefl two)))
    (pw_le_pw t (effective_product_le_budget N X d q m f a b dim dimR R scale hdim))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexBound
