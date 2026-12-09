import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerWindowPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerTailClassSummand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerRefutation
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.PrimeTest

/-!
# The tail of a class sum times a fixed number, over a window without primes of the class

The summand of the class sum at the integer `t` is
`entryWeight l K P a b u v den t · progressionValue q t`: the sampled von Mangoldt weight times the
sampled `t^(-s)`, `Re s = a/b`, times the scaled indicator of the class one modulo `q`. Let `Z` be
a fixed Gaussian rational, and let `t₂ ≤ t₁` be two cuts with the anchors `a₂/b` and `a₁/b` left of
`a/b`: `a = a₁ + δ₁ = a₂ + δ₂`. The kernel enters only through the two hypotheses

    |ceilWeight K δ₁ b t₁ · Z| ≤ A/2^K,    |ceilWeight K δ₂ b t₂ · Z| ≤ A/2^K

(`PrimeWindowTowerTailSummand.ceil_weight_absorbed` with `Z` the value of the kernel).

* `entry_beyond`: for `t ≥ t₀` and the anchor `a₀` at the cut `t₀`,
  `|summand · Z| ≤ rowConstant·(binaryLength t·(rootWeight K a₀ b t + 1))/8^K`.
* `entry_vanishes`: if no prime `p ≡ 1 (mod q)` lies in `[t₂, t₁]`, the summand is zero at every
  `t` of this interval that is not a prime power with the exponent at least `2`.
* `entry_row`: for every `t ≥ t₂`, `t ≤ N`, the bound of `entry_beyond` with the far weight at the
  anchor `a₁` plus the weights at the anchor `a₂` over the proper prime powers.
* `tail_bound`: if the anchor `a₁/b` has the gap `g` and `4·a₂ = 3·b`, `N·binaryLength N ≤ 2^K` and
  `A ≤ 3·2^K`, then the sum over `t₂ ≤ t ≤ N` satisfies

      |(Σ summand)·Z| ≤ 9·(count q + 1)·(16·g² + 398).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerWindowSummand

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.PairedSum (mixB mix_at sum_mix)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open ComplexQuarticVariation (weightedPhase)
open GeneratedExponentTables (count subst_count)
open GaussianCoefficientNameBounds (bounded_radius_mono subst_unit unit unit_positive)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul qzero subst_qmul)
open GaussianRationalMetric (bounded subst_bounded)
open StandardGaussianFiniteFolds (naturalPoint)
open GaussianRationalPowerAlgebra (swap_last)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open RawCharacterDyadicRate (gap)
open RetainedCharacterProgressionColumn (progressionValue residueBit residue_iff_identity
  subst_progressionValue)
open RetainedEulerWeightedProduct (logWeight)
open RetainedPrimePowerCoefficients (base exponent indicator indicator_support)
open RetainedPrimePowerConvolution (log_weight_bound)
open PrimeRemainderComplexFiniteEuler (entryWeight subst_weightData weightBody weightData)
open PrimeRemainderEulerCharacterFubini (parameters subst_parameters)
open PrimeWindowSupplyDecision (intervalEmpty interval_empty_at)
open PrimeWindowSupplyReduction (subst_intervalRow)
open PrimeWindowTowerClassSum (progression_entry)
open PrimeWindowTowerHeadAgreement (progression_value_bounded)
open PrimeWindowTowerOrthogonality (progressionBody)
open PrimeWindowTowerTailModulus (weighted_phase_above)
open PrimeWindowTowerTailSumDyadic
open PrimeWindowTowerTailSumTransfer
open PrimeWindowTowerTailSummand (bounded_scale_transfer ceilWeight)
open PrimeWindowTowerWindowPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## One summand -/

/-- The summand of the class sum at the integer `t`. -/
def entryTerm (q l K P a b u v den t : PTm n) : PTm n :=
  qmul (entryWeight l K P a b u v den t) (progressionValue q t)

/-- The constant of the bounds for one summand. -/
def rowConstant (q K A : PTm n) : PTm n := num 3*succ (count q)*(A*unit K)

/-- The denominator `8^K`. -/
def rowBottom (K : PTm n) : PTm n := (unit K*unit K)*unit K

theorem row_bottom_positive (K : PTm n) : Γ ⊢[PRAAx] le one (rowBottom K) :=
  positive_product _ _ (positive_product _ _ (unit_positive K) (unit_positive K)) (unit_positive K)

/-- **A summand beyond a cut.** -/
theorem entry_beyond (q l K P a b u v den t t₀ a₀ δ Z A : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hden : Γ ⊢[PRAAx] le one den) (ht₀ : Γ ⊢[PRAAx] le one t₀) (ht : Γ ⊢[PRAAx] le t₀ t)
    (ha : Γ ⊢[PRAAx] a ≐ a₀+δ)
    (absorbed : Γ ⊢[PRAAx] bounded (qmul (ceilWeight K δ b t₀) Z) A (unit K)) :
    Γ ⊢[PRAAx] bounded (qmul (entryTerm q l K P a b u v den t) Z)
      (rowConstant q K A*(binaryLength t*succ (rootWeight K a₀ b t))) (rowBottom K) := by
  let LW := logWeight l t
  let WP := weightedPhase K P a b u v den t
  let PV := progressionValue q t
  have hD := unit_positive (Γ := Γ) K
  have phase : Γ ⊢[PRAAx] WP ≐ weightedPhase K P (a₀+δ) b u v den t := by
    ipra_congr (weightedPhase (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) :
      PTm 8) with [.eqRefl K, .eqRefl P, ha, .eqRefl b, .eqRefl u, .eqRefl v, .eqRefl den,
        .eqRefl t]
  have modulus := weighted_phase_above K P a₀ δ b u v den t t₀ hb ht₀ ht hden
  have factor := bounded_scale_transfer WP Z (num 3*succ (rootWeight K a₀ b t))
    (succ (rootWeight K δ b t₀)) (unit K*unit K) (unit K) A (unit K) (Common.one_le_succ _)
    (positive_product _ _ hD hD) hD hD
    (bound_congr phase.eqSymm (by ipra_ring) (.eqRefl _) modulus) absorbed
  have coefficient : Γ ⊢[PRAAx] bounded (qmul LW PV) (binaryLength t*succ (count q)) (one*one) :=
    bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one)
    (log_weight_bound l t (binaryLength t) (binary_length_correct t).andE₁)
    (progression_value_bounded q t)
  have all := bounded_product _ _ _ _ _ _ (positive_product _ _ (le_refl one) (le_refl one))
    (row_bottom_positive K) coefficient factor
  have shuffle : Γ ⊢[PRAAx] qmul (qmul (qmul LW WP) PV) Z ≐ qmul (qmul LW PV) (qmul WP Z) :=
    (qmul_congr (swap_last LW WP PV) (.eqRefl Z)).eqTrans (qmul_associative (qmul LW PV) WP Z)
  exact bound_congr shuffle.eqSymm (by unfold rowConstant; ipra_ring)
    (by unfold rowBottom; ipra_ring) all

/-! ## The window -/

private theorem natural_congr {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] naturalPoint x ≐ naturalPoint y := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h]
    using [NonprincipalExponentCoefficient.subst_naturalPoint]

private theorem natural_zero {x : PTm n} (h : Γ ⊢[PRAAx] x ≐ zero) :
    Γ ⊢[PRAAx] naturalPoint x ≐ qzero :=
  natural_congr h

/-- The summand vanishes off the prime powers. -/
theorem entry_inactive (q l K P a b u v den t : PTm n) (h : Γ ⊢[PRAAx] indicator t ≐ zero) :
    Γ ⊢[PRAAx] entryTerm q l K P a b u v den t ≐ qzero := by
  have mask : Γ ⊢[PRAAx] naturalPoint (indicator t) ≐ qzero := natural_zero h
  have log : Γ ⊢[PRAAx] logWeight l t ≐ qzero :=
    (qmul_congr mask (.eqRefl (ComplexPhase.logSample l (base t)))).eqTrans (qmul_zero_left _)
  have weight : Γ ⊢[PRAAx] entryWeight l K P a b u v den t ≐ qzero :=
    (qmul_congr log (.eqRefl (weightedPhase K P a b u v den t))).eqTrans (qmul_zero_left _)
  exact (qmul_congr weight (.eqRefl (progressionValue q t))).eqTrans (qmul_zero_left _)

/-- The scaled indicator vanishes off the class one. -/
theorem progression_value_zero (q t : PTm n) (hq : Γ ⊢[PRAAx] le two q) (ht : Γ ⊢[PRAAx] le one t)
    (off : Γ ⊢[PRAAx] neg (rem t q ≐ one)) : Γ ⊢[PRAAx] progressionValue q t ≐ qzero := by
  have hq1 := le_trans Common.one_le_two hq
  have r1 : Γ ⊢[PRAAx] rem one q ≐ one :=
    (Division.div_mod_of_lt (Common.pos_of_one_le hq1) hq).andE₂
  have off' : Γ ⊢[PRAAx] neg (rem (monus t one) q ≐ zero) :=
    .impI (.impE off.wk
      (((residue_iff_identity t q ht hq1).wk.iffMp Prf.hyp0).eqTrans r1.wk))
  have bit : Γ ⊢[PRAAx] residueBit t q ≐ zero := eqb_of_ne off'
  have value : Γ ⊢[PRAAx] succ (count q)*residueBit t q ≐ zero :=
    (congrMul (.eqRefl _) bit).eqTrans (mul_zero _)
  exact natural_zero value

/-- **The summand vanishes in a window without primes of the class**, except at the prime powers
with the exponent at least `2`. -/
theorem entry_vanishes (q l K P a b u v den t lo hi : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (empty : Γ ⊢[PRAAx] intervalEmpty q lo hi) (hlo : Γ ⊢[PRAAx] le lo t)
    (hhi : Γ ⊢[PRAAx] le t hi) (active : Γ ⊢[PRAAx] indicator t ≐ one)
    (small : Γ ⊢[PRAAx] lt (exponent t) two) :
    Γ ⊢[PRAAx] entryTerm q l K P a b u v den t ≐ qzero := by
  have support := indicator_support t active
  have e1 : Γ ⊢[PRAAx] exponent t ≐ one :=
    le_antisymm (Order.le_of_lt_succ small) support.andE₂.andE₁
  have value : Γ ⊢[PRAAx] base t ≐ t :=
    ((congrAp2 powF e1 (.eqRefl (base t))).eqTrans (pw_one (base t))).eqSymm.eqTrans
      support.andE₂.andE₂
  have code : Γ ⊢[PRAAx]
      le one (ap1 LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage.primeCode t) :=
    le_congr (.eqRefl _) (congrAp1 _ value)
      (le_congr (.eqRefl _) (test_of_prime support.andE₁).eqSymm (le_refl one))
  have ht : Γ ⊢[PRAAx] le one t :=
    le_congr (.eqRefl _) value (le_trans Common.one_le_two support.andE₁.andE₁)
  have off : Γ ⊢[PRAAx] neg (rem t q ≐ one) :=
    .impI (interval_empty_at q lo hi t empty.wk
      (.andI code.wk (.andI Prf.hyp0 (.andI hlo.wk hhi.wk))))
  exact (qmul_congr (.eqRefl (entryWeight l K P a b u v den t))
    (progression_value_zero q t hq ht off)).eqTrans (qmul_zero_right _)

/-! ## One row of the tail -/

/-- The parameters of the two families of weights: the far weight at the anchor `a₁`, and the
weights at the anchor `a₂` over the proper prime powers up to `N`. -/
def tailWeights (K b a₁ a₂ N : PTm n) : PTm n :=
  pairT (massData K a₁ b) (pairT N (massData K a₂ b))

ipra_subst tailWeights

/-- **One row of the tail.** -/
theorem entry_row (q l K P a b u v den i N t₁ t₂ a₁ a₂ δ₁ δ₂ Z A : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den) (hq : Γ ⊢[PRAAx] le two q)
    (h₂ : Γ ⊢[PRAAx] le one t₂) (h₁ : Γ ⊢[PRAAx] le one t₁)
    (e₁ : Γ ⊢[PRAAx] a ≐ a₁+δ₁) (e₂ : Γ ⊢[PRAAx] a ≐ a₂+δ₂)
    (far : Γ ⊢[PRAAx] bounded (qmul (ceilWeight K δ₁ b t₁) Z) A (unit K))
    (near : Γ ⊢[PRAAx] bounded (qmul (ceilWeight K δ₂ b t₂) Z) A (unit K))
    (empty : Γ ⊢[PRAAx] intervalEmpty q t₂ t₁)
    (ht : Γ ⊢[PRAAx] le t₂ (succ i)) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] bounded (qmul (entryTerm q l K P a b u v den (succ i)) Z)
      (rowConstant q K A*inst2 (mixB ceilBody powerBody) i (tailWeights K b a₁ a₂ N))
      (rowBottom K) := by
  let t := succ i
  let C := rowConstant q K A
  let G := inst2 (mixB ceilBody powerBody) i (tailWeights K b a₁ a₂ N)
  have split : Γ ⊢[PRAAx] G ≐ inst2 ceilBody i (massData K a₁ b)+
      inst2 powerBody i (pairT N (massData K a₂ b)) := mix_at _ _ _ _ _
  have enlarge {Δ : List (Fm PTm n)} {x y : PTm n} (h : Δ ⊢[PRAAx] bounded x (C*y) (rowBottom K))
      (hy : Δ ⊢[PRAAx] le y G) : Δ ⊢[PRAAx] bounded x (C*G) (rowBottom K) :=
    bounded_radius_mono _ _ _ _ _ (row_bottom_positive K) (row_bottom_positive K)
      (mul_le_mul_right _ (mul_le_mul_left C hy)) h
  have nothing {Δ : List (Fm PTm n)}
      (h : Δ ⊢[PRAAx] entryTerm q l K P a b u v den t ≐ qzero) :
      Δ ⊢[PRAAx] bounded (qmul (entryTerm q l K P a b u v den t) Z) (C*G) (rowBottom K) :=
    bound_congr ((qmul_congr h (.eqRefl Z)).eqTrans (qmul_zero_left Z)).eqSymm (.eqRefl _)
      (.eqRefl _) (zero_bounded _ _ (row_bottom_positive K))
  have cases : Γ ⊢[PRAAx] (indicator t ≐ zero) ⋎ (indicator t ≐ one) := by
    unfold indicator; apply LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases
  have row₂ := entry_beyond q l K P a b u v den t t₂ a₂ δ₂ Z A hb hden h₂ ht e₂ near
  ipra_cases lt_or_le t t₁ as [hlt, hge] with [hq, empty, ht, hi, hb, hden, h₁, e₁, far, split, cases, row₂]
  · ipra_cases cases as [h0, h1] with [hq, empty, ht, hi, hlt, split, row₂]
    · exact nothing (entry_inactive q l K P a b u v den t h0)
    · ipra_cases lt_or_le (exponent t) two as [hsmall, hbig] with [hq, empty, ht, hi, hlt, h1, split, row₂]
      · exact nothing (entry_vanishes q l K P a b u v den t t₂ t₁ hq empty ht (le_of_lt hlt) h1 hsmall)
      · have point := power_point K a₂ b N i hi h1 hbig
        exact enlarge row₂ (le_trans (le_congr (ceil_body_at i K a₂ b) (.eqRefl _) point)
          (le_congr (.eqRefl _) split.eqSymm (le_add_left _ _)))
  · have row₁ := entry_beyond q l K P a b u v den t t₁ a₁ δ₁ Z A hb hden h₁ hge e₁ far
    exact enlarge row₁ (le_congr (ceil_body_at i K a₁ b) split.eqSymm (le_add_right _ _))

/-! ## The tail -/

ipra_subst ceilWeight
ipra_subst rowConstant [subst_count]
ipra_subst rowBottom

ipra_subst intervalEmpty [neg, subst_intervalRow, subst_up_shift']

/-- **The tail of the class sum times a fixed number.** The sum runs over `m < t ≤ N`, the cuts
satisfy `t₂ ≤ m + 1`, and no prime `p ≡ 1 (mod q)` lies in `[t₂, t₁]`. -/
theorem tail_bound (q c l K P a b u v den m N g t₁ t₂ a₁ a₂ δ₁ δ₂ Z A : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] le one g) (h₂ : Γ ⊢[PRAAx] le one t₂) (h₁ : Γ ⊢[PRAAx] le one t₁)
    (e₁ : Γ ⊢[PRAAx] a ≐ a₁+δ₁) (e₂ : Γ ⊢[PRAAx] a ≐ a₂+δ₂)
    (gapped : Γ ⊢[PRAAx] gap g a₁ b) (quarter : Γ ⊢[PRAAx] num 4*a₂ ≐ num 3*b)
    (far : Γ ⊢[PRAAx] bounded (qmul (ceilWeight K δ₁ b t₁) Z) A (unit K))
    (near : Γ ⊢[PRAAx] bounded (qmul (ceilWeight K δ₂ b t₂) Z) A (unit K))
    (empty : Γ ⊢[PRAAx] intervalEmpty q t₂ t₁)
    (hm : Γ ⊢[PRAAx] le t₂ (succ m)) (hN : Γ ⊢[PRAAx] le m N)
    (hK : Γ ⊢[PRAAx] le (N*binaryLength N) (unit K)) (hA : Γ ⊢[PRAAx] le A (num 3*unit K)) :
    Γ ⊢[PRAAx] bounded
      (qmul
        (sum (offB (progressionBody weightBody)) (monus N m)
          (pairT m (parameters q c (weightData l K P a b u v den)))) Z)
      (num 9*succ (count q)*(num 16*(g*g)+num 398)) one := by
  let x := parameters q c (weightData l K P a b u v den)
  let y := tailWeights K b a₁ a₂ N
  let G := mixB ceilBody powerBody
  have hE := row_bottom_positive (Γ := Γ) K
  have rows : Γ ⊢[PRAAx] weightedRows (offB (progressionBody weightBody)) (offB G) (monus N m)
      (pairT m x) (pairT m y) Z (rowConstant q K A) (rowBottom K) := by
    unfold weightedRows
    ipra_enter [hi] with [hb, hden, hq, h₂, h₁, e₁, e₂, far, near, empty, hm, hN]
      using [x, y, subst_pairT, subst_parameters, subst_weightData, subst_tailWeights,
        subst_rowConstant, subst_rowBottom, subst_ceilWeight, subst_intervalEmpty, subst_bounded,
        subst_qmul, subst_unit, subst_le, two, one, PTm.subst_monus]
    have inside := le_congr (add_succ _ _) (eq_add_of_le hN).eqSymm (add_le_add_left (Syn.shift m) hi)
    have above := le_trans hm (Order.succ_le_succ (le_add_right (Syn.shift m) (var 0)))
    have row := entry_row (Syn.shift q) (Syn.shift l) (Syn.shift K) (Syn.shift P) (Syn.shift a)
      (Syn.shift b) (Syn.shift u) (Syn.shift v) (Syn.shift den) (Syn.shift m+var 0)
      (Syn.shift N) (Syn.shift t₁) (Syn.shift t₂) (Syn.shift a₁) (Syn.shift a₂) (Syn.shift δ₁)
      (Syn.shift δ₂) (Syn.shift Z) (Syn.shift A) hb hden hq h₂ h₁ e₁ e₂ far near empty above inside
    exact bound_congr
      (qmul_congr ((inst2_offB_pair _ _ _ _).eqTrans (progression_entry _ _ _ _ _ _ _ _ _ _ _))
        (.eqRefl (Syn.shift Z))).eqSymm
      (congrMul (.eqRefl (rowConstant (Syn.shift q) (Syn.shift K) (Syn.shift A)))
        (inst2_offB_pair _ _ _ _)).eqSymm
      (.eqRefl (rowBottom (Syn.shift K))) row
  have total := weighted_sum_bound _ _ _ _ _ _ _ _ hE rows
  have far_sum := ceil_sum_bound g K a₁ b N hb hg gapped hK
  have power_sum := power_sum_bound K a₂ b N N hb quarter hK
  have cut := tail_sum_le (Γ := Γ) G m N y hN
  have weights : Γ ⊢[PRAAx] le (ap2 (sumF (offB G)) (monus N m) (pairT m y))
      ((num 16*(g*g)+num 398)*unit K) := by
    have split : Γ ⊢[PRAAx] ap2 (sumF G) N y ≐ ap2 (sumF ceilBody) N (massData K a₁ b)+
        ap2 (sumF powerBody) N (pairT N (massData K a₂ b)) := sum_mix _ _ _ _ _
    have whole := le_congr (.eqRefl _) split cut
    ipra_le sl whole+sl far_sum+sl power_sum
  refine bounded_radius_mono _ _ _ _ _ hE (le_refl one) ?_ total
  unfold rowConstant rowBottom
  ipra_le 3*𝔞 (succ (count q))*𝔞 A*𝔞 (unit K)*sl weights+
    3*𝔞 (succ (count q))*𝔞 (unit K)*𝔞 (unit K)*(16*𝔞 g*𝔞 g+398)*sl hA

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerWindowSummand
