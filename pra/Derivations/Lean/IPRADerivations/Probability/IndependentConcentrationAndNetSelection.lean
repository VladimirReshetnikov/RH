import IPRADerivations.Core.SumOrder
import IPRADerivations.Probability.ProductPower
import IPRADerivations.Probability.UnionUtility
import IPRADerivations.Probability.Variance
import IPRADerivations.DiophantineNumberTheory.PrimePowerProximity

/-!
# Exponential Concentration for Non-Identical Independent Observables and Dilation-Net Selection

General finite-probability concentration and simultaneous net-selection derivations inside embedded
iPRA (`Prf PRAAx`) with zero `GRH` imports, formalizing the finite concentration and simultaneous
dilation-net steps highlighted in `pra/Derivations/RH-PRIME-BANDS.md` (lines 368–389) and
Section 3.4 of the December 11, 2026 ERH preprint (`A fundamental domain common to the chosen
dilations`):

1. **Section 1 (`AlgebraicMGFEnvelopes`)**:
   - `ceilDiv`, `le_mul_ceilDiv`, `mul_ceilDiv_lt`: integer ceiling-quotient bounds.
   - `pow_add_slope_upper`, `secant_convex_pow`: discrete secant convexity
     `c · B^y · q^{c - y} ≤ (c - y) · q^c + y · B^c` for `q ≤ B` and `y ≤ c`.
   - `binomial_quadratic_upper`: cleared quadratic binomial envelope
     `q^2 (q + p)^c ≤ (q^2 + c p q + c^2 p^2) q^c` for `p · c ≤ q`.
   - `bernoulli_linear_lower`, `bernoulli_doubling_block`, `bernoulli_exp_two_pow`:
     rational-step Bernoulli doubling `2 · q^L ≤ (q + p)^L` (`L = ⌊q / p⌋ + 1`) and iterated
     binary exponential growth `2^K · q^E ≤ (q + p)^E` whenever `K · (⌊q / p⌋ + 1) ≤ E`.
   - `popoviciu_pointwise`, `popoviciu_variance_bound`: cleared Popoviciu variance bound
     `4 W ∑_{a < M} w(a) X(a)^2 ≤ 4 S^2 + W^2 c^2` for `0 ≤ X(a) ≤ c`.
   - `bernoulli_mgf_single_coord`: single-coordinate rational-base MGF upper bound
     `(∑_{a < M} w(a) (B^*)^{R Y(a)} (q^*)^{R c - R Y(a)}) · (q^*)^{m + b} ≤ W (q^*)^{R c} (B^*)^{m + b}`
     at resolution `R = q L₀`, `q^* = q R`, `B^* = q^* + p`, ceiling mean `m = ⌈R S / W⌉`, and
     quadratic Bernstein proxy `b = ⌈L₀ p S c / W⌉`.

2. **Section 2 (`NonIdenticalProductLaw`)**:
   - Base-`M` product law `nonidWeight w r t M x = ∏_{j < r} w(j, dg_j t, x)` for **non-identically
     distributed** independent coordinates `j < r`.
   - `nonid_product_expect_prod`: exact multiplicativity of product expectations
     `∑_{t < M^r} P_r(t) ∏_{j < r} F(j, dg_j t, x) = ∏_{j < r} (∑_{a < M} w(j, a, x) F(j, a, x))`.
   - `nonid_product_total`: `∑_{t < M^r} P_r(t) = ∏_{j < r} W_j`.

3. **Section 3 (`ExponentialBernsteinHoeffding`)**:
   - `upward_mgf_product_bound`, `nonid_outcome_mgf_factor`, `upward_exponential_concentration`:
     `exp`-free `2^{-K}` upward exponential Bernstein–Hoeffding tail inequality for non-identical
     independent bounded observables `0 ≤ Y(j, a) ≤ c(j)`:
     `2^K · ∑_{t < M^r} P_r(t) · [M_sum + E ≤ R · ∑_{j < r} Y(j, dg_j t)] ≤ ∏_{j < r} W_j`.
   - `downward_exponential_concentration`: dual `2^{-K}` downward tail inequality for
     `0 ≤ X(j, a) ≤ c(j)` via `Y(j, a) = c(j) - X(j, a)`:
     `2^K · ∑_{t < M^r} P_r(t) · [R · ∑_{j < r} X(j, dg_j t) + (M_flip + E) ≤ R · ∑_{j < r} c(j)] ≤ ∏_{j < r} W_j`.

4. **Section 4 (`GroupedDeviationAndNetSelection`)**:
   - `grouped_downward_cover`, `grouped_downward_union_concentration`: partitioning a sum into `G`
     groups bounds `2^K · P(∑_{g < G} S_g < ∑_{g < G} T_g) ≤ G · T_total` when each group satisfies
     a `2^{-K}` downward tail bound.
   - `netWitness`, `simultaneous_net_witness`: explicit primitive-recursive bounded-search witness
     `ω_⋆ < Ω` achieving `1 ≤ P(ω_⋆)` and `∀ s < N_net, bad(ω_⋆, s) = 0` simultaneously across all
     `N_net` dilation-net points whenever `G · N_net < 2^K`.

5. **Section 5 (`DoubleTrimStabilityAndPrimeBands`)**:
   - `double_trim_band_transfer`, `double_trim_weighted_sum_transfer`,
     `uniform_dilation_net_lower_bound`: every dilation `s` within log-distance `τ` of some net
     point `s_k` inherits the doubly trimmed weighted band lower bound on the singly trimmed bands.
   - `prime_band_disjoint_cells`: via `PrimePowerProximity.unique_in_band`, enlarged neighborhoods
     `[L, U]` with `B · U < (B + 1) · L` contain `q`-power lifts of at most one prime `p ≤ B`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Probability.IndependentConcentration

open_ipra exports
open LeanProofs.IPRA.Probability.ProductPower (dg dg_low dg_top peel_sum)
open LeanProofs.IPRA.Probability.UnionUtility (sg_le_self UB aw union_bound)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.DiophantineNumberTheory

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Discrete Secant Convexity, Binomial Quadratic Envelope, and Bernoulli Doubling -/

/-- Ceiling integer quotient `⌈X / W⌉ = ⌊(X + (W - 1)) / W⌋` for `1 ≤ W`. -/
def ceilDiv (X W : PTm n) : PTm n :=
  quo (X + pred W) W

/-- `X ≤ W · ceilDiv X W` whenever `1 ≤ W`. -/
theorem le_mul_ceilDiv (X W : PTm n) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] le X (W * ceilDiv X W) := by
  have hWp : Γ ⊢[PRAAx] W ≐ succ (pred W) := Common.pos_of_one_le hW
  have hlt : Γ ⊢[PRAAx] lt (X + pred W) (W * succ (quo (X + pred W) W)) :=
    Division.lt_mul_succ_quo (x := X + pred W) hWp
  unfold ceilDiv
  ipra_le sl hlt with -natEq hWp

/-- `W · ceilDiv X W < X + W` whenever `1 ≤ W`. -/
theorem mul_ceilDiv_lt (X W : PTm n) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] lt (W * ceilDiv X W) (X + W) := by
  have hWp : Γ ⊢[PRAAx] W ≐ succ (pred W) := Common.pos_of_one_le hW
  have hle : Γ ⊢[PRAAx] le (quo (X + pred W) W * W) (X + pred W) :=
    Division.quo_mul_le (x := X + pred W) hWp
  unfold ceilDiv
  ipra_le sl hle with natEq hWp

/-- Mean-value upper bound on `(q + p)^{y + 1}`:
`(q + p)^{y + 1} ≤ q^{y + 1} + (y + 1) · (q + p)^y · p`. -/
theorem pow_add_slope_upper (q p y : PTm n) :
    Γ ⊢[PRAAx] le (pw (q + p) (succ y)) (pw q (succ y) + succ y * pw (q + p) y * p) := by
  ipra_induct y
  · ipra_rw [pw_succ (q + p) zero, pw_succ q zero, pw_zero (q + p), pw_zero q]
    ipra_le 0
  · ipra_step [ih]
    let q' := Syn.subst (fun i => var i.succ) q
    let p' := Syn.subst (fun i => var i.succ) p
    let k := (var 0 : PTm (n + 1))
    ipra_le 𝔞 q' * sl ih + (𝔞 k + 1) * 𝔞 p' * 𝔞 p' * 𝔞 (pw (q' + p') k) with
      natEq (pw_succ q' (succ k)) -
      natEq (pw_succ (q' + p') (succ k)) +
      (𝔞 k + 1) * 𝔞 p' * natEq (pw_succ (q' + p') k)

private theorem secant_convex_add (q p y d : PTm n) :
    Γ ⊢[PRAAx] le ((y + d) * (pw (q + p) y * pw q d))
      (d * pw q (y + d) + y * pw (q + p) (y + d)) := by
  ipra_induct d
  · ipra_rw [add_zero y, pw_zero q]
    ipra_le 0
  · ipra_step [ih]
    let q' := Syn.subst (fun i => var i.succ) q
    let p' := Syn.subst (fun i => var i.succ) p
    let y' := Syn.subst (fun i => var i.succ) y
    let k := (var 0 : PTm (n + 1))
    ipra_cases (zero_or_succ y') as [hy0, hys] with [ih]
    · have eB0 : _ ⊢[PRAAx] pw (q' + p') y' ≐ one :=
        (congrAp2 powF hy0 (.eqRefl _)).eqTrans (pw_zero _)
      have eyd : _ ⊢[PRAAx] pw q' (y' + succ k) ≐ pw q' (succ k) :=
        congrAp2 powF ((congrAdd hy0 (.eqRefl _)).eqTrans (zero_add _)) (.eqRefl _)
      ipra_le 0 with
        (𝔞 k + 1) * natEq eyd +
        (𝔞 (pw (q' + p') (y' + succ k)) - 𝔞 (pw (q' + p') y') * 𝔞 (pw q' (succ k))) * natEq hy0 -
        (𝔞 k + 1) * 𝔞 (pw q' (succ k)) * natEq eB0
    · let ctxOf {Γ₀ : List (Fm PTm (n + 1))} {φ} (_ : Γ₀ ⊢[PRAAx] φ) := Γ₀
      let Δy := ctxOf hys
      change Δy ⊢[PRAAx] _
      have hsl' : Δy ⊢[PRAAx] le (pw (q' + p') y')
          (pw q' y' + y' * pw (q' + p') (pred y') * p') :=
        le_congr (congrAp2 powF hys.eqSymm (.eqRefl _))
          (congrAdd (congrAp2 powF hys.eqSymm (.eqRefl _))
            (congrMul (congrMul hys.eqSymm (.eqRefl _)) (.eqRefl _)))
          (pow_add_slope_upper q' p' (pred y'))
      have hqB_d : Δy ⊢[PRAAx] le (pw q' (succ k)) (pw (q' + p') (succ k)) :=
        pw_le_pw (succ k) (le_add_right q' p')
      have eB_split : Δy ⊢[PRAAx] pw (q' + p') (pred y') * pw (q' + p') (succ k) ≐
          pw (q' + p') (y' + k) := by
        have esum : Δy ⊢[PRAAx] pred y' + succ k ≐ y' + k := by
          ipra_lc -natEq hys
        exact (pw_add (q' + p') (pred y') (succ k)).eqSymm.eqTrans
          (congrAp2 powF esum (.eqRefl _))
      have eq_yd : Δy ⊢[PRAAx] pw q' (y' + succ k) ≐ pw q' (y' + k) * q' :=
        (congrAp2 powF (add_succ y' k) (.eqRefl _)).eqTrans (pw_succ _ _)
      have eq_add_y : Δy ⊢[PRAAx] pw q' y' * pw q' (succ k) ≐ pw q' (y' + succ k) :=
        (pw_add q' y' (succ k)).eqSymm
      have eB_yd : Δy ⊢[PRAAx] pw (q' + p') (y' + succ k) ≐ pw (q' + p') (y' + k) * (q' + p') :=
        (congrAp2 powF (add_succ y' k) (.eqRefl _)).eqTrans (pw_succ _ _)
      ipra_le 𝔞 q' * sl ih + 𝔞 (pw q' (succ k)) * sl hsl' +
        (𝔞 y' * 𝔞 p' * 𝔞 (pw (q' + p') (pred y'))) * sl hqB_d with
        -(𝔞 y' + 𝔞 k) * 𝔞 (pw (q' + p') y') * natEq (pw_succ q' k) +
        𝔞 k * natEq eq_yd -
        natEq eq_add_y -
        (𝔞 y' * 𝔞 p') * natEq eB_split +
        𝔞 y' * natEq eB_yd

/-- **Discrete secant convexity of `y ↦ B^y · q^{c - y}`**:
for `q ≤ B` and `y ≤ c`, `c · B^y · q^{c - y} ≤ (c - y) · q^c + y · B^c`. -/
theorem secant_convex_pow (q B c y : PTm n)
    (hqB : Γ ⊢[PRAAx] le q B) (hyc : Γ ⊢[PRAAx] le y c) :
    Γ ⊢[PRAAx] le (c * (pw B y * pw q (monus c y)))
      (monus c y * pw q c + y * pw B c) := by
  let p := monus B q
  let d := monus c y
  have heB : Γ ⊢[PRAAx] q + p ≐ B := (eq_add_of_le hqB).eqSymm
  have hec : Γ ⊢[PRAAx] y + d ≐ c := (eq_add_of_le hyc).eqSymm
  have hcore := secant_convex_add (Γ := Γ) q p y d
  exact le_congr
    (congrMul hec (congrMul (congrAp2 powF (.eqRefl y) heB) (.eqRefl _)))
    (congrAdd (congrMul (.eqRefl d) (congrAp2 powF hec (.eqRefl q)))
      (congrMul (.eqRefl y) (congrAp2 powF hec heB)))
    hcore

/-- **Cleared quadratic binomial envelope**:
whenever `p · c ≤ q`, `q^2 · (q + p)^c ≤ (q^2 + c · p · q + c^2 · p^2) · q^c`. -/
theorem binomial_quadratic_upper (q p c : PTm n) (hpc : Γ ⊢[PRAAx] le (p * c) q) :
    Γ ⊢[PRAAx] le (q * q * pw (q + p) c)
      ((q * q + c * p * q + c * c * p * p) * pw q c) := by
  let P : Fm PTm (n + 1) :=
    le (Syn.shift q * Syn.shift q * pw (Syn.shift q + Syn.shift p) (var 0))
      ((Syn.shift q * Syn.shift q + var 0 * Syn.shift p * Syn.shift q +
        var 0 * var 0 * Syn.shift p * Syn.shift p) * pw (Syn.shift q) (var 0))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst c) := by
    refine qfIndUpTo c (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, PTm.subst_mul, PTm.subst_add, subst_ap2, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      ipra_rw [pw_zero (q + p), pw_zero q]
      ipra_le 0
    · simp only [P, subst_le, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
        subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let k := (var 0 : PTm (n + 1))
      let q' := Syn.shift q
      let p' := Syn.shift p
      let Δ : List (Fm PTm (n + 1)) := lt k (Syn.shift c) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hpc' : Δ ⊢[PRAAx] le (p' * Syn.shift c) q' := by
        have hs := hpc.shift
        simp only [Fm.shift, subst_le, PTm.subst_mul] at hs
        exact (hs.wk.wk : Δ ⊢[PRAAx] _)
      have hpk : Δ ⊢[PRAAx] le (p' * k) q' :=
        le_trans (mul_le_mul_left p' (le_of_lt Prf.hyp0)) hpc'
      have eB : Δ ⊢[PRAAx] pw (q' + p') (succ k) ≐ pw (q' + p') k * (q' + p') := pw_succ _ _
      have eqk : Δ ⊢[PRAAx] pw q' (succ k) ≐ pw q' k * q' := pw_succ _ _
      ipra_le (𝔞 q' + 𝔞 p') * sl ih +
        (𝔞 k * 𝔞 p' * 𝔞 p' * 𝔞 (pw q' k)) * sl hpk +
        (𝔞 q' * 𝔞 p' * 𝔞 p') * 𝔞 (pw q' k) with
        -(𝔞 q' * 𝔞 q') * natEq eB +
        (𝔞 q' * 𝔞 q' + (𝔞 k + 1) * 𝔞 p' * 𝔞 q' + (𝔞 k + 1) * (𝔞 k + 1) * 𝔞 p' * 𝔞 p') * natEq eqk
  simp only [P, subst_le, PTm.subst_mul, PTm.subst_add, subst_ap2, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main

/-- **Homogeneous Bernoulli linear lower bound**:
for all `q, p, m`, `q^m · (q + m · p) ≤ q · (q + p)^m`. -/
theorem bernoulli_linear_lower (q p m : PTm n) :
    Γ ⊢[PRAAx] le (pw q m * (q + m * p)) (q * pw (q + p) m) := by
  ipra_induct m
  · ipra_rw [pw_zero q, pw_zero (q + p)]
    ipra_le 0
  · ipra_step [ih]
    let q' := Syn.subst (fun i => var i.succ) q
    let p' := Syn.subst (fun i => var i.succ) p
    ipra_le (𝔞 q' + 𝔞 p') * sl ih +
      𝔞 (var 0) * 𝔞 p' * 𝔞 p' * 𝔞 (pw q' (var 0)) with
      𝔞 q' * natEq (pw_succ (q' + p') (var 0)) -
      (𝔞 q' + (𝔞 (var 0) + 1) * 𝔞 p') * natEq (pw_succ q' (var 0))

/-- **Rational-step Bernoulli doubling block**:
for `1 ≤ p` and `L = quo q p + 1`, `2 · q^L ≤ (q + p)^L`. -/
theorem bernoulli_doubling_block (q p : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let L := quo q p + one
    Γ ⊢[PRAAx] le (two * pw q L) (pw (q + p) L) := by
  intro L
  ipra_cases (zero_or_succ q) as [hq0, hqs] with [hp]
  · have hL : ((q ≐ zero) :: Γ) ⊢[PRAAx] le one L := by
      unfold L; exact le_add_left one (quo q p)
    have hLpos := Common.pos_of_one_le hL
    have hqL0 : ((q ≐ zero) :: Γ) ⊢[PRAAx] pw q L ≐ zero := by
      have e1 : ((q ≐ zero) :: Γ) ⊢[PRAAx] pw q L ≐ pw zero (succ (pred L)) :=
        congrAp2 powF hLpos hq0
      exact e1.eqTrans ((pw_succ zero (pred L)).eqTrans (mul_zero _))
    have hBL : ((q ≐ zero) :: Γ) ⊢[PRAAx] le one (pw (q + p) L) :=
      pw_one_le (le_trans hp (le_add_left p q)) L
    ipra_le 1 + sl hBL with -2 * natEq hqL0
  · have hq1 := Common.one_le_of_pos hqs
    have hp_pos := Common.pos_of_one_le hp
    have hqp := Division.lt_mul_succ_quo (x := q) hp_pos
    have hLp : ((q ≐ succ (pred q)) :: Γ) ⊢[PRAAx] le q (L * p) := by
      unfold L; ipra_le 1 + sl hqp
    have hbern := bernoulli_linear_lower (Γ := (q ≐ succ (pred q)) :: Γ) q p L
    have h2q : ((q ≐ succ (pred q)) :: Γ) ⊢[PRAAx] le (q * (two * pw q L)) (q * pw (q + p) L) := by
      ipra_le sl hbern + 𝔞 (pw q L) * sl hLp
    exact Common.mul_cancel_le hq1 h2q

/-- **Iterated binary exponential growth**:
for `1 ≤ p`, `L = quo q p + 1`, and `K * L ≤ E`, `2^K · q^E ≤ (q + p)^E`. -/
theorem bernoulli_exp_two_pow (q p K E : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hKE : Γ ⊢[PRAAx] le (K * (quo q p + one)) E) :
    Γ ⊢[PRAAx] le (pw two K * pw q E) (pw (q + p) E) := by
  let L := quo q p + one
  have hdbl : Γ ⊢[PRAAx] le (two * pw q L) (pw (q + p) L) := bernoulli_doubling_block q p hp
  have hpow : Γ ⊢[PRAAx] le (pw (two * pw q L) K) (pw (pw (q + p) L) K) := pw_le_pw K hdbl
  have hsplit : Γ ⊢[PRAAx] E ≐ K * L + monus E (K * L) := eq_add_of_le hKE
  have htail : Γ ⊢[PRAAx] le (pw q (monus E (K * L))) (pw (q + p) (monus E (K * L))) :=
    pw_le_pw (monus E (K * L)) (le_add_right q p)
  have eLHS : Γ ⊢[PRAAx] pw (two * pw q L) K * pw q (monus E (K * L)) ≐ pw two K * pw q E := by
    have e1 : Γ ⊢[PRAAx] pw (two * pw q L) K ≐ pw two K * pw (pw q L) K := pw_mul_bases two (pw q L) K
    have e2 : Γ ⊢[PRAAx] pw (pw q L) K ≐ pw q (L * K) := pw_mul q L K
    have e3 : Γ ⊢[PRAAx] pw q E ≐ pw q (L * K) * pw q (monus E (K * L)) :=
      (congrAp2 powF (hsplit.eqTrans (congrAdd (mul_comm K L) (.eqRefl _))) (.eqRefl q)).eqTrans
        (pw_add q (L * K) (monus E (K * L)))
    ipra_lc natEq e1 * 𝔞 (pw q (monus E (K * L))) +
      𝔞 (pw two K) * natEq e2 * 𝔞 (pw q (monus E (K * L))) -
      𝔞 (pw two K) * natEq e3
  have eRHS : Γ ⊢[PRAAx] pw (pw (q + p) L) K * pw (q + p) (monus E (K * L)) ≐ pw (q + p) E := by
    have e2 : Γ ⊢[PRAAx] pw (pw (q + p) L) K ≐ pw (q + p) (L * K) := pw_mul (q + p) L K
    have e3 : Γ ⊢[PRAAx] pw (q + p) E ≐ pw (q + p) (L * K) * pw (q + p) (monus E (K * L)) :=
      (congrAp2 powF (hsplit.eqTrans (congrAdd (mul_comm K L) (.eqRefl _))) (.eqRefl (q + p))).eqTrans
        (pw_add (q + p) (L * K) (monus E (K * L)))
    ipra_lc natEq e2 * 𝔞 (pw (q + p) (monus E (K * L))) - natEq e3
  exact le_congr eLHS eRHS
    (by ipra_le sl hpow * 𝔞 (pw q (monus E (K * L))) + 𝔞 (pw (pw (q + p) L) K) * sl htail)

/-- Pointwise Popoviciu inequality: `x ≤ c ⟹ 4 x (c - x) ≤ c^2`. -/
theorem popoviciu_pointwise (x c : PTm n) (hxc : Γ ⊢[PRAAx] le x c) :
    Γ ⊢[PRAAx] le (num 4 * x * monus c x) (c * c) := by
  have heq : Γ ⊢[PRAAx] x + monus c x ≐ c := (eq_add_of_le hxc).eqSymm
  have had := Variance.ad_sq (Γ := Γ) x (monus c x)
  ipra_le 𝔞 (ad x (monus c x)) * 𝔞 (ad x (monus c x)) with
    -natEq had - (𝔞 x + 𝔞 (monus c x) + 𝔞 c) * natEq heq

/-- Product of two `2`-variable bodies `f(a, x) · g(a, x)`. -/
def mulBody (f g : PTm 2) : PTm 2 := f * g

theorem inst2_mulBody (f g : PTm 2) (i x : PTm n) :
    inst2 (mulBody f g) i x = inst2 f i x * inst2 g i x := by
  simp [mulBody, inst2]

/-- Cleared Popoviciu variance bound on `[0, c]`:
if `X(a) ≤ c` for all `a < M`, then `4 W ∑_{a < M} w(a) X(a)^2 ≤ 4 S^2 + W^2 c^2`, where
`W = ∑_{a < M} w(a)` and `S = ∑_{a < M} w(a) X(a)`. -/
theorem popoviciu_variance_bound (w X : PTm 2) (M c x : PTm n)
    (hbd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ le (inst2 X (var 0) (Syn.shift x)) (Syn.shift c))) :
    let W := ap2 (sumF w) M x
    let S := ap2 (sumF (mulBody w X)) M x
    let Q := ap2 (sumF (mulBody w (mulBody X X))) M x
    Γ ⊢[PRAAx] le (num 4 * W * Q) (num 4 * S * S + W * W * c * c) := by
  intro W S Q
  have hQ_and_S : Γ ⊢[PRAAx] le Q (c * S) ⋏ le S (W * c) := by
    let P : Fm PTm (n + 1) :=
      le (ap2 (sumF (mulBody w (mulBody X X))) (var 0) (Syn.shift x))
        (Syn.shift c * ap2 (sumF (mulBody w X)) (var 0) (Syn.shift x)) ⋏
      le (ap2 (sumF (mulBody w X)) (var 0) (Syn.shift x))
        (ap2 (sumF w) (var 0) (Syn.shift x) * Syn.shift c)
    have main : Γ ⊢[PRAAx] P.subst (Syn.inst M) := by
      refine qfIndUpTo M ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
      · simp only [P, Fm.subst_and, subst_le, subst_ap2, PTm.subst_mul, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift]
        ipra_rw [sum_zero (mulBody w (mulBody X X)) x, sum_zero (mulBody w X) x, sum_zero w x]
        exact .andI (by ipra_le 0) (by ipra_le 0)
      · simp only [P, Fm.subst_and, subst_le, subst_ap2, PTm.subst_mul,
          ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let Δ := lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift
        change Δ ⊢[PRAAx] _
        have ih : Δ ⊢[PRAAx] P := Prf.hyp1
        have hx_le : Δ ⊢[PRAAx] le (inst2 X (var 0) (Syn.shift x)) (Syn.shift c) :=
          (hbd.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
        have eQ := sum_succ' (Γ := Δ) (mulBody w (mulBody X X)) (var 0) (Syn.shift x)
        have eS := sum_succ' (Γ := Δ) (mulBody w X) (var 0) (Syn.shift x)
        have eW := sum_succ' (Γ := Δ) w (var 0) (Syn.shift x)
        rw [inst2_mulBody, inst2_mulBody] at eQ
        rw [inst2_mulBody] at eS
        refine .andI ?_ ?_
        · ipra_le sl ih.andE₁ +
            (𝔞 (inst2 w (var 0) (Syn.shift x)) * 𝔞 (inst2 X (var 0) (Syn.shift x))) * sl hx_le with
            natEq eQ - 𝔞 (Syn.shift c) * natEq eS
        · ipra_le sl ih.andE₂ + 𝔞 (inst2 w (var 0) (Syn.shift x)) * sl hx_le with
            natEq eS - natEq eW * 𝔞 (Syn.shift c)
    simp only [P, Fm.subst_and, subst_le, subst_ap2, PTm.subst_mul, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] at main
    exact main
  have hpop : Γ ⊢[PRAAx] le (num 4 * S * monus (W * c) S) ((W * c) * (W * c)) :=
    popoviciu_pointwise S (W * c) hQ_and_S.andE₂
  have heq : Γ ⊢[PRAAx] S + monus (W * c) S ≐ W * c :=
    (eq_add_of_le hQ_and_S.andE₂).eqSymm
  ipra_le 4 * 𝔞 W * sl hQ_and_S.andE₁ + sl hpop with 4 * 𝔞 S * natEq heq

/-- Single-coordinate MGF summand `w(a, x) · (B^*)^{R · Y(a, x)} · (q^*)^{R c ∸ R Y(a, x)}`,
over `0 = a`, `1 = ⟨⟨B^*, q^*⟩, ⟨⟨R, c⟩, x⟩⟩`. -/
def singleMgfBody (w Y : PTm 2) : PTm 2 :=
  let bq := fstT (var 1)
  let rcx := sndT (var 1)
  let rc := fstT rcx
  let x := sndT rcx
  let BS := fstT bq
  let qS := sndT bq
  let R := fstT rc
  let c := sndT rc
  let ya := Syn.subst ![var 0, x] Y
  let wa := Syn.subst ![var 0, x] w
  wa * (pw BS (R * ya) * pw qS (monus (R * c) (R * ya)))

theorem singleMgfBody_at (w Y : PTm 2) (a BS qS R c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (singleMgfBody w Y) a (pairT (pairT BS qS) (pairT (pairT R c) x)) ≐
      inst2 w a x * (pw BS (R * inst2 Y a x) * pw qS (monus (R * c) (R * inst2 Y a x))) := by
  let par := pairT (pairT BS qS) (pairT (pairT R c) x)
  have hw : Syn.subst ![a, par] (Syn.subst ![var 0, sndT (sndT (var 1))] w) =
      inst2 w a (sndT (sndT par)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hy : Syn.subst ![a, par] (Syn.subst ![var 0, sndT (sndT (var 1))] Y) =
      inst2 Y a (sndT (sndT par)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have h0 : inst2 (singleMgfBody w Y) a par =
      inst2 w a (sndT (sndT par)) *
        (pw (fstT (fstT par)) (fstT (fstT (sndT par)) * inst2 Y a (sndT (sndT par))) *
          pw (sndT (fstT par))
            (monus (fstT (fstT (sndT par)) * sndT (fstT (sndT par)))
              (fstT (fstT (sndT par)) * inst2 Y a (sndT (sndT par))))) := by
    simp only [singleMgfBody, inst2, PTm.subst_mul, PTm.subst_monus, subst_ap2, pw,
      subst_fstT, subst_sndT, Syn.subst_var, hw, hy]
    rfl
  rw [h0]
  have ex : Γ ⊢[PRAAx] sndT (sndT par) ≐ x := (snd_pair _ _).sndE
  have eBS : Γ ⊢[PRAAx] fstT (fstT par) ≐ BS := (fst_pair _ _).fstE
  have eqS : Γ ⊢[PRAAx] sndT (fstT par) ≐ qS := (fst_pair _ _).sndE
  have eR : Γ ⊢[PRAAx] fstT (fstT (sndT par)) ≐ R := (snd_pair _ _).fstE.fstE
  have ec : Γ ⊢[PRAAx] sndT (fstT (sndT par)) ≐ c := (snd_pair _ _).fstE.sndE
  have eY : Γ ⊢[PRAAx] inst2 Y a (sndT (sndT par)) ≐ inst2 Y a x := congrInst2 Y (.eqRefl a) ex
  exact congrMul (congrInst2 w (.eqRefl a) ex)
    (congrMul (congrAp2 powF (congrMul eR eY) eBS)
      (congrAp2 powF (congrMonus (congrMul eR ec) (congrMul eR eY)) eqS))

/-- **Exact single-coordinate rational-base MGF upper bound**:
for `1 ≤ W = ∑_{a < M} w(a)`, `0 ≤ Y(a) ≤ c` (`a < M`), `S = ∑_{a < M} w(a) Y(a)`,
`1 ≤ q`, `1 ≤ L₀`, `p · c ≤ q`, `R = q · L₀`, `q^* = q · R`, `B^* = q^* + p`,
`m = ceilDiv (R · S) W`, and `b = ceilDiv (L₀ · p · S · c) W`,
`(∑_{a < M} w(a) (B^*)^{R Y(a)} (q^*)^{R c - R Y(a)}) · (q^*)^{m + b} ≤ W · (q^*)^{R c} · (B^*)^{m + b}`. -/
theorem bernoulli_mgf_single_coord (w Y : PTm 2) (M c p q L₀ x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL₀ : Γ ⊢[PRAAx] le one L₀)
    (hW : Γ ⊢[PRAAx] le one (ap2 (sumF w) M x))
    (hpc : Γ ⊢[PRAAx] le (p * c) q)
    (hY : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 Y (var 0) (Syn.shift x)) (Syn.shift c))) :
    let W := ap2 (sumF w) M x
    let S := ap2 (sumF (mulBody w Y)) M x
    let R := q * L₀
    let qS := q * R
    let BS := qS + p
    let m := ceilDiv (R * S) W
    let b := ceilDiv (L₀ * p * S * c) W
    let par := pairT (pairT BS qS) (pairT (pairT R c) x)
    Γ ⊢[PRAAx] le (ap2 (sumF (singleMgfBody w Y)) M par * pw qS (m + b))
      (W * pw qS (R * c) * pw BS (m + b)) := by
  intro W S R qS BS m b par
  have hR1 : Γ ⊢[PRAAx] le one R := Common.one_le_mul q L₀ hq hL₀
  have hqS1 : Γ ⊢[PRAAx] le one qS := Common.one_le_mul q R hq hR1
  have hqB_pow : Γ ⊢[PRAAx] le (pw qS (R * c)) (pw BS (R * c)) :=
    pw_le_pw (R * c) (le_add_right qS p)
  let ΔP := monus (pw BS (R * c)) (pw qS (R * c))
  have hΔP_eq : Γ ⊢[PRAAx] pw qS (R * c) + ΔP ≐ pw BS (R * c) := (eq_add_of_le hqB_pow).eqSymm
  have hstep1 : Γ ⊢[PRAAx] le ((R * c) * ap2 (sumF (singleMgfBody w Y)) M par)
      (W * ((R * c) * pw qS (R * c)) + R * S * ΔP) := by
    let P : Fm PTm (n + 1) :=
      le (Syn.shift (R * c) * ap2 (sumF (singleMgfBody w Y)) (var 0) (Syn.shift par))
        (ap2 (sumF w) (var 0) (Syn.shift x) * Syn.shift ((R * c) * pw qS (R * c)) +
          Syn.shift R * ap2 (sumF (mulBody w Y)) (var 0) (Syn.shift x) * Syn.shift ΔP)
    have main : Γ ⊢[PRAAx] P.subst (Syn.inst M) := by
      refine qfIndUpTo M (le_QF _ _) ?_ ?_
      · simp only [P, subst_le, PTm.subst_mul, PTm.subst_add, subst_ap2, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift]
        ipra_rw [sum_zero (singleMgfBody w Y) par, sum_zero w x, sum_zero (mulBody w Y) x]
        ipra_le 0
      · simp only [P, subst_le, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
          subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let a := (var 0 : PTm (n + 1))
        let Δs : List (Fm PTm (n + 1)) := lt a (Syn.shift M) :: P :: Γ.map Fm.shift
        change Δs ⊢[PRAAx] _
        have ih : Δs ⊢[PRAAx] P := Prf.hyp1
        have hYa_le : Δs ⊢[PRAAx] le (inst2 Y a (Syn.shift x)) (Syn.shift c) :=
          (hY.allOpen.wk.wk : Δs ⊢[PRAAx] _).impE Prf.hyp0
        have hRY_le : Δs ⊢[PRAAx] le (Syn.shift R * inst2 Y a (Syn.shift x)) (Syn.shift R * Syn.shift c) :=
          mul_le_mul_left (Syn.shift R) hYa_le
        have hqB_s : Δs ⊢[PRAAx] le (Syn.shift qS) (Syn.shift BS) := by
          simp only [BS, PTm.subst_add, Syn.shift]; exact le_add_right (Syn.shift qS) (Syn.shift p)
        have hsec_a := secant_convex_pow (Γ := Δs)
          (Syn.shift qS) (Syn.shift BS) (Syn.shift R * Syn.shift c)
          (Syn.shift R * inst2 Y a (Syn.shift x)) hqB_s hRY_le
        have hmon_eq : Δs ⊢[PRAAx]
            (Syn.shift R * inst2 Y a (Syn.shift x)) +
              monus (Syn.shift R * Syn.shift c) (Syn.shift R * inst2 Y a (Syn.shift x)) ≐
            Syn.shift R * Syn.shift c :=
          (eq_add_of_le hRY_le).eqSymm
        have hΔP_s : Δs ⊢[PRAAx] pw (Syn.shift qS) (Syn.shift R * Syn.shift c) + Syn.shift ΔP ≐
            pw (Syn.shift BS) (Syn.shift R * Syn.shift c) := by
          have hs := hΔP_eq.shift
          simp only [Fm.shift, Fm.subst_eq, PTm.subst_add, PTm.subst_mul, subst_ap2, pw] at hs
          exact (hs.wk.wk : Δs ⊢[PRAAx] _)
        have eM := sum_succ' (Γ := Δs) (singleMgfBody w Y) a (Syn.shift par)
        have eW := sum_succ' (Γ := Δs) w a (Syn.shift x)
        have eS := sum_succ' (Γ := Δs) (mulBody w Y) a (Syn.shift x)
        rw [inst2_mulBody] at eS
        have hpar_s : Syn.shift par =
            pairT (pairT (Syn.shift BS) (Syn.shift qS))
              (pairT (pairT (Syn.shift R) (Syn.shift c)) (Syn.shift x)) := by
          simp [par, Syn.shift]
        have eAt : Δs ⊢[PRAAx] inst2 (singleMgfBody w Y) a (Syn.shift par) ≐
            inst2 w a (Syn.shift x) *
              (pw (Syn.shift BS) (Syn.shift R * inst2 Y a (Syn.shift x)) *
                pw (Syn.shift qS) (monus (Syn.shift R * Syn.shift c) (Syn.shift R * inst2 Y a (Syn.shift x)))) := by
          rw [hpar_s]
          exact singleMgfBody_at w Y a (Syn.shift BS) (Syn.shift qS) (Syn.shift R) (Syn.shift c) (Syn.shift x)
        have hRc_s : Syn.shift (R * c) = Syn.shift R * Syn.shift c := by simp [Syn.shift]
        have hRcpw_s : Syn.shift ((R * c) * pw qS (R * c)) =
            (Syn.shift R * Syn.shift c) * pw (Syn.shift qS) (Syn.shift R * Syn.shift c) := by
          simp [Syn.shift]
        dsimp only [P] at ih
        rw [hRc_s, hRcpw_s] at ih ⊢
        ipra_le sl ih + 𝔞 (inst2 w a (Syn.shift x)) * sl hsec_a with
          (𝔞 (Syn.shift R) * 𝔞 (Syn.shift c)) * (natEq eM + natEq eAt) -
          natEq eW * ((𝔞 (Syn.shift R) * 𝔞 (Syn.shift c)) * 𝔞 (pw (Syn.shift qS) (Syn.shift R * Syn.shift c))) -
          𝔞 (Syn.shift R) * natEq eS * 𝔞 (Syn.shift ΔP) +
          𝔞 (inst2 w a (Syn.shift x)) *
            (𝔞 (pw (Syn.shift qS) (Syn.shift R * Syn.shift c)) * natEq hmon_eq -
              (𝔞 (Syn.shift R) * 𝔞 (inst2 Y a (Syn.shift x))) * natEq hΔP_s)
    simp only [P, subst_le, PTm.subst_mul, PTm.subst_add, subst_ap2, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] at main
    exact main
  ipra_cases (zero_or_succ c) as [hc0, hcs] with [hW, hpc, hY, hR1, hqS1, hΔP_eq, hstep1]
  · let Δ0 : List (Fm PTm n) := (c ≐ zero) :: Γ
    change Δ0 ⊢[PRAAx] _
    have hsum_eq_W : Δ0 ⊢[PRAAx] ap2 (sumF (singleMgfBody w Y)) M par ≐ W := by
      refine sum_congr_bounded (singleMgfBody w Y) w par x M (.allI (.impI ?_))
      let Δ1 : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift M) :: Δ0.map Fm.shift
      change Δ1 ⊢[PRAAx] _
      have hYa_le : Δ1 ⊢[PRAAx] le (inst2 Y (var 0) (Syn.shift x)) (Syn.shift c) :=
        (hY.allOpen.wk : Δ1 ⊢[PRAAx] _).impE Prf.hyp0
      have hc0' : Δ1 ⊢[PRAAx] Syn.shift c ≐ zero := by
        have hs := hc0.shift
        simp only [Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_zero] at hs
        exact (hs.wk : Δ1 ⊢[PRAAx] _)
      have hYa0 : Δ1 ⊢[PRAAx] inst2 Y (var 0) (Syn.shift x) ≐ zero :=
        le_antisymm (le_congr (.eqRefl _) hc0' hYa_le) (zero_le _)
      have hRY0 : Δ1 ⊢[PRAAx] Syn.shift R * inst2 Y (var 0) (Syn.shift x) ≐ zero :=
        (congrMul (.eqRefl _) hYa0).eqTrans (mul_zero _)
      have hRc0 : Δ1 ⊢[PRAAx] Syn.shift R * Syn.shift c ≐ zero :=
        (congrMul (.eqRefl _) hc0').eqTrans (mul_zero _)
      have hmon0 : Δ1 ⊢[PRAAx] monus (Syn.shift R * Syn.shift c) (Syn.shift R * inst2 Y (var 0) (Syn.shift x)) ≐ zero :=
        (congrMonus hRc0 hRY0).eqTrans (monus_zero zero)
      have hp1 : Δ1 ⊢[PRAAx] pw (Syn.shift BS) (Syn.shift R * inst2 Y (var 0) (Syn.shift x)) ≐ one :=
        (congrAp2 powF hRY0 (.eqRefl _)).eqTrans (pw_zero _)
      have hp2 : Δ1 ⊢[PRAAx] pw (Syn.shift qS) (monus (Syn.shift R * Syn.shift c) (Syn.shift R * inst2 Y (var 0) (Syn.shift x))) ≐ one :=
        (congrAp2 powF hmon0 (.eqRefl _)).eqTrans (pw_zero _)
      have hpar_eq : Syn.shift par =
          pairT (pairT (Syn.shift BS) (Syn.shift qS))
            (pairT (pairT (Syn.shift R) (Syn.shift c)) (Syn.shift x)) := by
        simp [par, Syn.shift]
      rw [hpar_eq]
      refine (singleMgfBody_at w Y (var 0) (Syn.shift BS) (Syn.shift qS) (Syn.shift R) (Syn.shift c) (Syn.shift x)).eqTrans ?_
      ipra_lc 𝔞 (inst2 w (var 0) (Syn.shift x)) *
        (natEq hp1 * 𝔞 (pw (Syn.shift qS) (monus (Syn.shift R * Syn.shift c) (Syn.shift R * inst2 Y (var 0) (Syn.shift x)))) +
          natEq hp2)
    have hRc0 : Δ0 ⊢[PRAAx] pw qS (R * c) ≐ one :=
      (congrAp2 powF ((congrMul (.eqRefl R) hc0).eqTrans (mul_zero R)) (.eqRefl qS)).eqTrans (pw_zero qS)
    have hqB : Δ0 ⊢[PRAAx] le (pw qS (m + b)) (pw BS (m + b)) :=
      pw_le_pw (m + b) (le_add_right qS p)
    ipra_le 𝔞 W * sl hqB with
      natEq hsum_eq_W * 𝔞 (pw qS (m + b)) - 𝔞 W * natEq hRc0 * 𝔞 (pw BS (m + b))
  · let Δ : List (Fm PTm n) := (c ≐ succ (pred c)) :: Γ
    change Δ ⊢[PRAAx] _
    have hc1 : Δ ⊢[PRAAx] le one c := Common.one_le_of_pos hcs
    have hRc1 : Δ ⊢[PRAAx] le one (R * c) := Common.one_le_mul R c hR1 hc1
    have hpRc : Δ ⊢[PRAAx] le (p * (R * c)) qS := by
      unfold qS; ipra_le 𝔞 R * sl hpc
    have hbin : Δ ⊢[PRAAx] le (qS * qS * pw BS (R * c))
        ((qS * qS + (R * c) * p * qS + (R * c) * (R * c) * p * p) * pw qS (R * c)) :=
      binomial_quadratic_upper qS p (R * c) hpRc
    have hΔP_bd : Δ ⊢[PRAAx] le (qS * qS * ΔP)
        (((R * c) * p * qS + (R * c) * (R * c) * p * p) * pw qS (R * c)) := by
      ipra_le sl hbin with -(𝔞 qS * 𝔞 qS) * natEq hΔP_eq
    have hRS_m : Δ ⊢[PRAAx] le (R * S) (W * m) := le_mul_ceilDiv (R * S) W hW
    have hLpsc_b : Δ ⊢[PRAAx] le (L₀ * p * S * c) (W * b) := le_mul_ceilDiv (L₀ * p * S * c) W hW
    have hRqS : Δ ⊢[PRAAx] R * R * c ≐ qS * (L₀ * c) := by
      unfold qS R; ipra_ring
    have hcomb : Δ ⊢[PRAAx] le (((R * c) * qS) * (qS * ap2 (sumF (singleMgfBody w Y)) M par))
        (((R * c) * qS) * (W * (qS + (m + b) * p) * pw qS (R * c))) := by
      ipra_le 𝔞 qS * 𝔞 qS * sl hstep1 + 𝔞 R * 𝔞 S * sl hΔP_bd +
        (𝔞 (R * c) * 𝔞 qS * 𝔞 p * 𝔞 (pw qS (R * c))) * sl hRS_m +
        (𝔞 (R * c) * 𝔞 qS * 𝔞 p * 𝔞 (pw qS (R * c))) * sl hLpsc_b with
        (𝔞 (R * c) * 𝔞 S * 𝔞 p * 𝔞 p * 𝔞 (pw qS (R * c))) * natEq hRqS
    have hRcqS1 : Δ ⊢[PRAAx] le one ((R * c) * qS) := Common.one_le_mul _ _ hRc1 hqS1
    have hmid : Δ ⊢[PRAAx] le (qS * ap2 (sumF (singleMgfBody w Y)) M par)
        (W * (qS + (m + b) * p) * pw qS (R * c)) :=
      Common.mul_cancel_le hRcqS1 hcomb
    have hbern : Δ ⊢[PRAAx] le (pw qS (m + b) * (qS + (m + b) * p)) (qS * pw BS (m + b)) :=
      bernoulli_linear_lower qS p (m + b)
    have hfin_qS : Δ ⊢[PRAAx] le (qS * (ap2 (sumF (singleMgfBody w Y)) M par * pw qS (m + b)))
        (qS * (W * pw qS (R * c) * pw BS (m + b))) := by
      ipra_le 𝔞 (pw qS (m + b)) * sl hmid + 𝔞 W * 𝔞 (pw qS (R * c)) * sl hbern
    exact Common.mul_cancel_le hqS1 hfin_qS

/-! ## Section 2: Non-Identical Independent Product Law -/

section NonIdenticalProductLaw

/-- Given a 3-variable coordinate family `f(j, a, x)` (`0 = j`, `1 = a`, `2 = x`),
form `f(j, dg M j t, x)` over `0 = j`, `1 = ⟨t, ⟨M, x⟩⟩`. -/
def nonidDigitBody (f : PTm 3) : PTm 2 :=
  Syn.subst ![var 0, dg (fstT (sndT (var 1))) (var 0) (fstT (var 1)), sndT (sndT (var 1))] f

theorem nonidDigitBody_at (f : PTm 3) (j t M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (nonidDigitBody f) j (pairT t (pairT M x)) ≐ inst3 f j (dg M j t) x := by
  have hrw : inst2 (nonidDigitBody f) j (pairT t (pairT M x)) =
      inst3 f j (dg (fstT (sndT (pairT t (pairT M x)))) j (fstT (pairT t (pairT M x))))
        (sndT (sndT (pairT t (pairT M x)))) := by
    simp only [nonidDigitBody, inst2, inst3, Syn.subst_subst]
    congr 1; funext k; fin_cases k <;> simp
  rw [hrw]
  have hM : Γ ⊢[PRAAx] fstT (sndT (pairT t (pairT M x))) ≐ M := (snd_pair _ _).fstE
  have ht : Γ ⊢[PRAAx] fstT (pairT t (pairT M x)) ≐ t := fst_pair _ _
  have hx : Γ ⊢[PRAAx] sndT (sndT (pairT t (pairT M x))) ≐ x := (snd_pair _ _).sndE
  exact congrInst3 f (.eqRefl j)
    (congrAp2 remF (congrAp2 quoF ht (congrAp2 powF (.eqRefl j) hM)) hM) hx

theorem nonid_low_congr (f : PTm 3) {M a u r x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      (inst2 (nonidDigitBody f) (var 0) (Syn.shift (pairT (a * pw M r + u) (pairT M x))) ≐
       inst2 (nonidDigitBody f) (var 0) (Syn.shift (pairT u (pairT M x))))) := by
  have hM' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift M ≐ succ (pred (Syn.shift M)) := by
    have hs := hM.shift
    simp only [Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_succ, PTm.subst_pred] at hs
    exact hs
  refine .allI (.impI ?_)
  let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift r) :: Γ.map Fm.shift
  simp only [shift_pairT]
  rw [show Syn.shift (a * pw M r + u) = Syn.shift a * pw (Syn.shift M) (Syn.shift r) + Syn.shift u by
    simp [Syn.shift]]
  refine (nonidDigitBody_at f _ _ _ _).eqTrans (.eqTrans ?_ (nonidDigitBody_at f _ _ _ _).eqSymm)
  exact congrInst3 f (.eqRefl _) (dg_low (hM'.wk : Δ ⊢[PRAAx] _) Prf.hyp0) (.eqRefl _)

/-- Product weight `P_r(t) = ∏_{j < r} w(j, dg_j t, x)`. -/
def nonidWeight (w : PTm 3) (r t M x : PTm n) : PTm n :=
  ap2 (prodF (nonidDigitBody w)) r (pairT t (pairT M x))

/-- Multiplicative observable `∏_{j < r} F(j, dg_j t, x)`. -/
def nonidProdObs (F : PTm 3) (r t M x : PTm n) : PTm n :=
  ap2 (prodF (nonidDigitBody F)) r (pairT t (pairT M x))

/-- Additive observable `∑_{j < r} X(j, dg_j t, x)`. -/
def nonidSumObs (X : PTm 3) (r t M x : PTm n) : PTm n :=
  ap2 (sumF (nonidDigitBody X)) r (pairT t (pairT M x))

theorem nonidProd_peel (f : PTm 3) {M a u r x : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (ha : Γ ⊢[PRAAx] lt a M)
    (hu : Γ ⊢[PRAAx] lt u (pw M r)) :
    Γ ⊢[PRAAx] ap2 (prodF (nonidDigitBody f)) (succ r) (pairT (a * pw M r + u) (pairT M x)) ≐
      ap2 (prodF (nonidDigitBody f)) r (pairT u (pairT M x)) * inst3 f r a x := by
  refine (Probability.ProductReplacement.prod_succ' _ _ _).eqTrans (congrMul ?_ ?_)
  · exact prod_congr_bounded _ _ _ _ _ (nonid_low_congr f hM)
  · exact (nonidDigitBody_at f _ _ _ _).eqTrans (congrInst3 f (.eqRefl r) (dg_top hM ha hu) (.eqRefl x))

theorem nonidSum_peel (X : PTm 3) {M a u r x : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (ha : Γ ⊢[PRAAx] lt a M)
    (hu : Γ ⊢[PRAAx] lt u (pw M r)) :
    Γ ⊢[PRAAx] nonidSumObs X (succ r) (a * pw M r + u) M x ≐
      nonidSumObs X r u M x + inst3 X r a x := by
  unfold nonidSumObs
  refine (sum_succ' _ _ _).eqTrans (congrAdd ?_ ?_)
  · exact sum_congr_bounded _ _ _ _ _ (nonid_low_congr X hM)
  · exact (nonidDigitBody_at X _ _ _ _).eqTrans (congrInst3 X (.eqRefl r) (dg_top hM ha hu) (.eqRefl x))

/-- Per-coordinate inner body `g(j, a, x)` viewed over `0 = a`, `1 = ⟨j, x⟩`. -/
def coordOutcomeBody (g : PTm 3) : PTm 2 :=
  Syn.subst ![fstT (var 1), var 0, sndT (var 1)] g

theorem coordOutcomeBody_at (g : PTm 3) (a j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordOutcomeBody g) a (pairT j x) ≐ inst3 g j a x := by
  have hrw : inst2 (coordOutcomeBody g) a (pairT j x) =
      inst3 g (fstT (pairT j x)) a (sndT (pairT j x)) := by
    simp only [coordOutcomeBody, inst2, inst3, Syn.subst_subst]
    congr 1; funext k; fin_cases k <;> simp
  rw [hrw]
  exact congrInst3 g (fst_pair j x) (.eqRefl a) (snd_pair j x)

/-- Per-coordinate sum `∑_{a < M} g(j, a, x)` viewed over `0 = j`, `1 = ⟨M, x⟩`. -/
def coordSumBody (g : PTm 3) : PTm 2 :=
  ap2 (sumF (coordOutcomeBody g)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem coordSumBody_at (g : PTm 3) (j M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordSumBody g) j (pairT M x) ≐
      ap2 (sumF (coordOutcomeBody g)) M (pairT j x) := by
  have hrw : inst2 (coordSumBody g) j (pairT M x) =
      ap2 (sumF (coordOutcomeBody g)) (fstT (pairT M x)) (pairT j (sndT (pairT M x))) := by
    simp [coordSumBody, inst2]
  rw [hrw]
  exact congrAp2 (sumF (coordOutcomeBody g)) (fst_pair M x) (congrPairT (.eqRefl j) (snd_pair M x))

/-- Outcome-level weighted observable `P_r(t) · ∏_{j < r} F(j, dg_j t, x)` over `0 = t`, `1 = ⟨r, ⟨M, x⟩⟩`. -/
def nonidWeightedProdBody (w F : PTm 3) : PTm 2 :=
  ap2 (prodF (nonidDigitBody w)) (fstT (var 1)) (pairT (var 0) (sndT (var 1))) *
  ap2 (prodF (nonidDigitBody F)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem nonidWeightedProdBody_at (w F : PTm 3) (t r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (nonidWeightedProdBody w F) t (pairT r (pairT M x)) ≐
      nonidWeight w r t M x * nonidProdObs F r t M x := by
  have hrw : inst2 (nonidWeightedProdBody w F) t (pairT r (pairT M x)) =
      ap2 (prodF (nonidDigitBody w)) (fstT (pairT r (pairT M x))) (pairT t (sndT (pairT r (pairT M x)))) *
      ap2 (prodF (nonidDigitBody F)) (fstT (pairT r (pairT M x))) (pairT t (sndT (pairT r (pairT M x)))) := by
    simp [nonidWeightedProdBody, inst2]
  rw [hrw]
  exact congrMul
    (congrAp2 (prodF (nonidDigitBody w)) (fst_pair _ _) (congrPairT (.eqRefl t) (snd_pair _ _)))
    (congrAp2 (prodF (nonidDigitBody F)) (fst_pair _ _) (congrPairT (.eqRefl t) (snd_pair _ _)))

/-- **Exact multiplicativity of expectations on the non-identical `r`-fold product space**:
for `1 ≤ M`,
`∑_{t < M^r} (∏_{j < r} w(j, dg_j t, x)) · (∏_{j < r} F(j, dg_j t, x))`
`≐ ∏_{j < r} (∑_{a < M} w(j, a, x) · F(j, a, x))`. -/
theorem nonid_product_expect_prod (w F : PTm 3) (r M x : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] ap2 (sumF (nonidWeightedProdBody w F)) (pw M r) (pairT r (pairT M x)) ≐
      ap2 (prodF (coordSumBody (w * F))) r (pairT M x) := by
  have hM : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le hM1
  let P : Fm PTm (n + 1) :=
    ap2 (sumF (nonidWeightedProdBody w F)) (pw (Syn.shift M) (var 0))
      (pairT (var 0) (pairT (Syn.shift M) (Syn.shift x))) ≐
    ap2 (prodF (coordSumBody (w * F))) (var 0) (pairT (Syn.shift M) (Syn.shift x))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst r) := by
    refine qfIndUpTo r trivial ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      have h0 : Γ ⊢[PRAAx] pw M zero ≐ succ zero := pw_zero M
      have eL1 : Γ ⊢[PRAAx] ap2 (sumF (nonidWeightedProdBody w F)) (pw M zero) (pairT zero (pairT M x)) ≐
          ap2 (sumF (nonidWeightedProdBody w F)) zero (pairT zero (pairT M x)) +
            inst2 (nonidWeightedProdBody w F) zero (pairT zero (pairT M x)) :=
        (congrAp2 (sumF _) h0 (.eqRefl _)).eqTrans (sum_succ' _ zero _)
      have eL2 : Γ ⊢[PRAAx] ap2 (sumF (nonidWeightedProdBody w F)) zero (pairT zero (pairT M x)) ≐ zero :=
        sum_zero _ _
      have eL3 : Γ ⊢[PRAAx] inst2 (nonidWeightedProdBody w F) zero (pairT zero (pairT M x)) ≐ one :=
        (nonidWeightedProdBody_at w F zero zero M x).eqTrans
          ((congrMul (prod_zero _ _) (prod_zero _ _)).eqTrans (one_mul one))
      have eR : Γ ⊢[PRAAx] ap2 (prodF (coordSumBody (w * F))) zero (pairT M x) ≐ one :=
        prod_zero _ _
      ipra_lc natEq eL1 + natEq eL2 + natEq eL3 - natEq eR
    · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let k := (var 0 : PTm (n + 1))
      let M' := Syn.shift M
      let x' := Syn.shift x
      let Δ : List (Fm PTm (n + 1)) := lt k (Syn.shift r) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hM' : Δ ⊢[PRAAx] M' ≐ succ (pred M') := by
        have hs := hM.shift
        simp only [Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_succ, PTm.subst_pred] at hs
        exact (hs.wk.wk : Δ ⊢[PRAAx] _)
      have hpeel : Δ ⊢[PRAAx]
          ap2 (sumF (nonidWeightedProdBody w F)) (pw M' (succ k)) (pairT (succ k) (pairT M' x')) ≐
          ap2 (sumF (BlockSum.blkB (nonidWeightedProdBody w F))) M'
            (pairT (pw M' k) (pairT (succ k) (pairT M' x'))) :=
        peel_sum (nonidWeightedProdBody w F) k M' (pairT (succ k) (pairT M' x'))
      let prevSum := ap2 (sumF (nonidWeightedProdBody w F)) (pw M' k) (pairT k (pairT M' x'))
      have hblk_sum : Δ ⊢[PRAAx]
          ap2 (sumF (BlockSum.blkB (nonidWeightedProdBody w F))) M'
            (pairT (pw M' k) (pairT (succ k) (pairT M' x'))) ≐
          prevSum * ap2 (sumF (coordOutcomeBody (w * F))) M' (pairT k x') := by
        let scaledOutcome : PTm 2 :=
          fstT (var 1) * Syn.subst ![var 0, sndT (var 1)] (coordOutcomeBody (w * F))
        have h1 : Δ ⊢[PRAAx]
            ap2 (sumF (BlockSum.blkB (nonidWeightedProdBody w F))) M'
              (pairT (pw M' k) (pairT (succ k) (pairT M' x'))) ≐
            ap2 (sumF scaledOutcome) M' (pairT prevSum (pairT k x')) := by
          refine sum_congr_bounded _ _ _ _ M' (.allI (.impI ?_))
          let a := (var 0 : PTm (n + 1 + 1))
          let Δa : List (Fm PTm (n + 1 + 1)) := lt a (Syn.shift M') :: Δ.map Fm.shift
          change Δa ⊢[PRAAx] _
          have ha : Δa ⊢[PRAAx] lt a (Syn.shift M') := Prf.hyp0
          have hM'' : Δa ⊢[PRAAx] Syn.shift M' ≐ succ (pred (Syn.shift M')) := by
            have hs := hM'.shift
            simp only [Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_succ, PTm.subst_pred] at hs
            exact (hs.wk : Δa ⊢[PRAAx] _)
          have hpar1 : Syn.shift (pairT (pw M' k) (pairT (succ k) (pairT M' x'))) =
              pairT (pw (Syn.shift M') (Syn.shift k))
                (pairT (succ (Syn.shift k)) (pairT (Syn.shift M') (Syn.shift x'))) := by
            simp [Syn.shift]
          rw [hpar1]
          have hba := BlockSum.blk_at (Γ := Δa) (nonidWeightedProdBody w F) a
            (pw (Syn.shift M') (Syn.shift k))
            (pairT (succ (Syn.shift k)) (pairT (Syn.shift M') (Syn.shift x')))
          have hsc_u : Δa ⊢[PRAAx]
              ap2 (sumF (offB (nonidWeightedProdBody w F))) (pw (Syn.shift M') (Syn.shift k))
                (pairT (a * pw (Syn.shift M') (Syn.shift k))
                  (pairT (succ (Syn.shift k)) (pairT (Syn.shift M') (Syn.shift x')))) ≐
              (inst3 w (Syn.shift k) a (Syn.shift x') * inst3 F (Syn.shift k) a (Syn.shift x')) *
                ap2 (sumF (nonidWeightedProdBody w F)) (pw (Syn.shift M') (Syn.shift k))
                  (pairT (Syn.shift k) (pairT (Syn.shift M') (Syn.shift x'))) := by
            refine sum_scale_bounded
              (offB (nonidWeightedProdBody w F)) (nonidWeightedProdBody w F)
              (pw (Syn.shift M') (Syn.shift k))
              (inst3 w (Syn.shift k) a (Syn.shift x') * inst3 F (Syn.shift k) a (Syn.shift x'))
              (pairT (Syn.shift k) (pairT (Syn.shift M') (Syn.shift x')))
              (pairT (a * pw (Syn.shift M') (Syn.shift k))
                (pairT (succ (Syn.shift k)) (pairT (Syn.shift M') (Syn.shift x'))))
              (.allI (.impI ?_))
            let u := (var 0 : PTm (n + 1 + 1 + 1))
            let M3 := Syn.shift (Syn.shift M')
            let k3 := Syn.shift (Syn.shift k)
            let x3 := Syn.shift (Syn.shift x')
            let a3 := Syn.shift a
            let Δu : List (Fm PTm (n + 1 + 1 + 1)) :=
              lt u (Syn.shift (pw (Syn.shift M') (Syn.shift k))) :: Δa.map Fm.shift
            change Δu ⊢[PRAAx] _
            have hu : Δu ⊢[PRAAx] lt u (pw M3 k3) := by
              have h0 : Δu ⊢[PRAAx] lt u (Syn.shift (pw (Syn.shift M') (Syn.shift k))) := Prf.hyp0
              simp only [M3, k3, Syn.shift, subst_ap2, pw] at h0 ⊢
              exact h0
            have ha3 : Δu ⊢[PRAAx] lt a3 M3 := by
              have hs := ha.shift
              simp only [Fm.shift, subst_lt] at hs
              exact (hs.wk : Δu ⊢[PRAAx] _)
            have hM3 : Δu ⊢[PRAAx] M3 ≐ succ (pred M3) := by
              have hs := hM''.shift
              simp only [Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_succ, PTm.subst_pred] at hs
              exact (hs.wk : Δu ⊢[PRAAx] _)
            rw [inst2_offB]
            simp only [shift_pairT]
            have hmul_s : Syn.shift (a * pw (Syn.shift M') (Syn.shift k)) = a3 * pw M3 k3 := by
              simp [a3, M3, k3, Syn.shift]
            have hk3s : Syn.shift (succ (Syn.shift k)) = succ k3 := by
              simp [k3, Syn.shift]
            rw [hmul_s, hk3s]
            have eOff : Δu ⊢[PRAAx]
                inst2 (nonidWeightedProdBody w F)
                  (fstT (pairT (a3 * pw M3 k3) (pairT (succ k3) (pairT M3 x3))) + u)
                  (sndT (pairT (a3 * pw M3 k3) (pairT (succ k3) (pairT M3 x3)))) ≐
                inst2 (nonidWeightedProdBody w F) (a3 * pw M3 k3 + u)
                  (pairT (succ k3) (pairT M3 x3)) :=
              congrInst2 (nonidWeightedProdBody w F) (congrAdd (fst_pair _ _) (.eqRefl u)) (snd_pair _ _)
            have eAt1 := nonidWeightedProdBody_at (Γ := Δu) w F (a3 * pw M3 k3 + u) (succ k3) M3 x3
            have ePw := nonidProd_peel (x := x3) w hM3 ha3 hu
            have ePF := nonidProd_peel (x := x3) F hM3 ha3 hu
            have eAt0 := nonidWeightedProdBody_at (Γ := Δu) w F u k3 M3 x3
            have hshift_fac : Syn.shift (inst3 w (Syn.shift k) a (Syn.shift x') *
                inst3 F (Syn.shift k) a (Syn.shift x')) =
                inst3 w k3 a3 x3 * inst3 F k3 a3 x3 := by
              simp only [PTm.subst_mul, inst3, Syn.shift, Syn.subst_subst]
              congr 1 <;> (congr 1; funext j; fin_cases j <;> simp [k3, a3, x3, Syn.shift])
            rw [hshift_fac]
            unfold nonidWeight nonidProdObs at eAt1 eAt0
            ipra_lc natEq eOff + natEq eAt1 +
              natEq ePw * 𝔞 (ap2 (prodF (nonidDigitBody F)) (succ k3) (pairT (a3 * pw M3 k3 + u) (pairT M3 x3))) +
              (𝔞 (ap2 (prodF (nonidDigitBody w)) k3 (pairT u (pairT M3 x3))) * 𝔞 (inst3 w k3 a3 x3)) * natEq ePF -
              (𝔞 (inst3 w k3 a3 x3) * 𝔞 (inst3 F k3 a3 x3)) * natEq eAt0
          have hR_sc : Δa ⊢[PRAAx]
              inst2 scaledOutcome a (Syn.shift (pairT prevSum (pairT k x'))) ≐
              Syn.shift prevSum *
                (inst3 w (Syn.shift k) a (Syn.shift x') * inst3 F (Syn.shift k) a (Syn.shift x')) := by
            have hrw : inst2 scaledOutcome a (Syn.shift (pairT prevSum (pairT k x'))) =
                fstT (pairT (Syn.shift prevSum) (pairT (Syn.shift k) (Syn.shift x'))) *
                  inst2 (coordOutcomeBody (w * F)) a
                    (sndT (pairT (Syn.shift prevSum) (pairT (Syn.shift k) (Syn.shift x')))) := by
              simp only [scaledOutcome, inst2, PTm.subst_mul, Syn.subst_subst, shift_pairT]
              congr 1
              · simp
              · congr 1; funext j; fin_cases j <;> simp
            rw [hrw]
            have hco := coordOutcomeBody_at (Γ := Δa) (w * F) a (Syn.shift k) (Syn.shift x')
            have hinst3_mul : inst3 (w * F) (Syn.shift k) a (Syn.shift x') =
                inst3 w (Syn.shift k) a (Syn.shift x') * inst3 F (Syn.shift k) a (Syn.shift x') := by
              simp [inst3]
            rw [hinst3_mul] at hco
            exact congrMul (fst_pair _ _)
              ((congrInst2 (coordOutcomeBody (w * F)) (.eqRefl a) (snd_pair _ _)).eqTrans hco)
          have hprev_s : Syn.shift prevSum =
              ap2 (sumF (nonidWeightedProdBody w F)) (pw (Syn.shift M') (Syn.shift k))
                (pairT (Syn.shift k) (pairT (Syn.shift M') (Syn.shift x'))) := by
            simp [prevSum, Syn.shift]
          rw [hprev_s] at hR_sc
          exact (hba.eqTrans hsc_u).eqTrans ((mul_comm _ _).eqTrans hR_sc.eqSymm)
        have h2 : Δ ⊢[PRAAx]
            ap2 (sumF scaledOutcome) M' (pairT prevSum (pairT k x')) ≐
            prevSum * ap2 (sumF (coordOutcomeBody (w * F))) M' (pairT k x') := by
          refine sum_scale_bounded scaledOutcome (coordOutcomeBody (w * F))
            M' prevSum (pairT k x') (pairT prevSum (pairT k x')) (.allI (.impI ?_))
          have hrw : inst2 scaledOutcome (var 0) (Syn.shift (pairT prevSum (pairT k x'))) =
              fstT (pairT (Syn.shift prevSum) (Syn.shift (pairT k x'))) *
                inst2 (coordOutcomeBody (w * F)) (var 0)
                  (sndT (pairT (Syn.shift prevSum) (Syn.shift (pairT k x')))) := by
            simp only [scaledOutcome, inst2, PTm.subst_mul, Syn.subst_subst, shift_pairT]
            congr 1
            · simp
            · congr 1; funext j; fin_cases j <;> simp
          rw [hrw]
          exact congrMul (fst_pair _ _) (congrInst2 (coordOutcomeBody (w * F)) (.eqRefl _) (snd_pair _ _))
        exact h1.eqTrans h2
      have hprod_s : Δ ⊢[PRAAx]
          ap2 (prodF (coordSumBody (w * F))) (succ k) (pairT M' x') ≐
          ap2 (prodF (coordSumBody (w * F))) k (pairT M' x') *
            ap2 (sumF (coordOutcomeBody (w * F))) M' (pairT k x') :=
        (Probability.ProductReplacement.prod_succ' _ _ _).eqTrans
          (congrMul (.eqRefl _) (coordSumBody_at (w * F) k M' x'))
      ipra_lc natEq hpeel + natEq hblk_sum +
        natEq ih * 𝔞 (ap2 (sumF (coordOutcomeBody (w * F))) M' (pairT k x')) -
        natEq hprod_s
  simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main

/-- Total mass `∏_{j < r} (∑_{a < M} w(j, a, x))` on the non-identical `r`-fold product space. -/
def nonidTotalMass (w : PTm 3) (r M x : PTm n) : PTm n :=
  ap2 (prodF (coordSumBody w)) r (pairT M x)

/-- Outcome-level product weight `P_r(t)` over `0 = t`, `1 = ⟨r, ⟨M, x⟩⟩`. -/
def nonidWeightBody (w : PTm 3) : PTm 2 :=
  ap2 (prodF (nonidDigitBody w)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem nonidWeightBody_at (w : PTm 3) (t r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (nonidWeightBody w) t (pairT r (pairT M x)) ≐ nonidWeight w r t M x := by
  have hrw : inst2 (nonidWeightBody w) t (pairT r (pairT M x)) =
      ap2 (prodF (nonidDigitBody w)) (fstT (pairT r (pairT M x)))
        (pairT t (sndT (pairT r (pairT M x)))) := by
    simp [nonidWeightBody, inst2]
  rw [hrw]
  exact congrAp2 (prodF (nonidDigitBody w)) (fst_pair _ _) (congrPairT (.eqRefl t) (snd_pair _ _))

/-- `∑_{t < M^r} P_r(t) ≐ ∏_{j < r} W_j` whenever `1 ≤ M`. -/
theorem nonid_product_total (w : PTm 3) (r M x : PTm n) (hM1 : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] ap2 (sumF (nonidWeightBody w)) (pw M r) (pairT r (pairT M x)) ≐
      nonidTotalMass w r M x := by
  have hexp := nonid_product_expect_prod w one r M x hM1
  have hL : Γ ⊢[PRAAx] ap2 (sumF (nonidWeightBody w)) (pw M r) (pairT r (pairT M x)) ≐
      ap2 (sumF (nonidWeightedProdBody w one)) (pw M r) (pairT r (pairT M x)) := by
    refine sum_congr_bounded _ _ _ _ (pw M r) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift (pw M r)) :: Γ.map Fm.shift
    change Δ ⊢[PRAAx] _
    simp only [shift_pairT]
    have e1 := nonidWeightBody_at (Γ := Δ) w (var 0) (Syn.shift r) (Syn.shift M) (Syn.shift x)
    have e2 := nonidWeightedProdBody_at (Γ := Δ) w one (var 0) (Syn.shift r) (Syn.shift M) (Syn.shift x)
    have eOne : Δ ⊢[PRAAx] nonidProdObs one (Syn.shift r) (var 0) (Syn.shift M) (Syn.shift x) ≐ one := by
      unfold nonidProdObs
      refine (prod_const_of (nonidDigitBody one) (Syn.shift r) one _ (.allI (.impI ?_))).eqTrans
        (pw_base_one (Syn.shift r))
      let Δ1 : List (Fm PTm (n + 1 + 1)) := lt (var 0) (Syn.shift (Syn.shift r)) :: Δ.map Fm.shift
      change Δ1 ⊢[PRAAx] _
      simp only [shift_pairT]
      have hs1 : Syn.shift (one : PTm (n + 1)) = one := by simp [Syn.shift, one]
      have hv0 : Syn.shift (var 0 : PTm (n + 1)) = var 1 := rfl
      rw [hs1, hv0]
      have h1 : inst3 (one : PTm 3) (var 0) (dg (Syn.shift (Syn.shift M)) (var 0) (var 1)) (Syn.shift (Syn.shift x)) = one := by
        simp [inst3, one]
      have edig : Δ1 ⊢[PRAAx]
          inst2 (nonidDigitBody one) (var 0) (pairT (var 1) (pairT (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift x)))) ≐
          inst3 (one : PTm 3) (var 0) (dg (Syn.shift (Syn.shift M)) (var 0) (var 1)) (Syn.shift (Syn.shift x)) :=
        nonidDigitBody_at (Γ := Δ1) one (var 0) (var 1) (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift x))
      rw [h1] at edig
      exact edig
    ipra_lc natEq e1 - natEq e2 - 𝔞 (nonidWeight w (Syn.shift r) (var 0) (Syn.shift M) (Syn.shift x)) * natEq eOne
  have hR : Γ ⊢[PRAAx] ap2 (prodF (coordSumBody (w * one))) r (pairT M x) ≐ nonidTotalMass w r M x := by
    unfold nonidTotalMass
    refine prod_congr_bounded _ _ _ _ r (.allI (.impI ?_))
    let Δ1 : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift r) :: Γ.map Fm.shift
    change Δ1 ⊢[PRAAx] _
    simp only [shift_pairT]
    refine (coordSumBody_at (w * one) (var 0) (Syn.shift M) (Syn.shift x)).eqTrans
      (.eqTrans ?_ (coordSumBody_at w (var 0) (Syn.shift M) (Syn.shift x)).eqSymm)
    refine sum_congr_bounded _ _ _ _ (Syn.shift M) (.allI (.impI ?_))
    let Δ2 : List (Fm PTm (n + 1 + 1)) := lt (var 0) (Syn.shift (Syn.shift M)) :: Δ1.map Fm.shift
    change Δ2 ⊢[PRAAx] _
    simp only [shift_pairT]
    have hv0 : Syn.shift (var 0 : PTm (n + 1)) = var 1 := rfl
    rw [hv0]
    have e1 := coordOutcomeBody_at (Γ := Δ2) (w * one) (var 0) (var 1) (Syn.shift (Syn.shift x))
    have e2 := coordOutcomeBody_at (Γ := Δ2) w (var 0) (var 1) (Syn.shift (Syn.shift x))
    have hmul : inst3 (w * one) (var 1) (var 0) (Syn.shift (Syn.shift x)) =
        inst3 w (var 1) (var 0) (Syn.shift (Syn.shift x)) * one := by
      simp [inst3, one]
    rw [hmul] at e1
    ipra_lc natEq e1 - natEq e2
  exact hL.eqTrans (hexp.eqTrans hR)

end NonIdenticalProductLaw

/-! ## Section 3: Upward and Downward `2^{-K}` Exponential Bernstein–Hoeffding Concentration -/

section ExponentialBernsteinHoeffding

/-- Indicator `[a ≤ b] = 1 ∸ sg(a ∸ b)`. -/
def leInd (a b : PTm n) : PTm n :=
  monus one (sg (monus a b))

theorem leInd_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] leInd a b ≐ one := by
  have hm : Γ ⊢[PRAAx] monus a b ≐ zero := h
  unfold leInd
  exact (congrMonus (.eqRefl one) ((Common.congrSg hm).eqTrans sg_zero)).eqTrans (monus_zero one)

theorem leInd_of_gt {a b : PTm n} (h : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] leInd a b ≐ zero := by
  have hm1 : Γ ⊢[PRAAx] le one (monus a b) := Common.one_le_monus_of_lt b a h
  have hmp : Γ ⊢[PRAAx] monus a b ≐ succ (pred (monus a b)) := Common.pos_of_one_le hm1
  unfold leInd
  exact (congrMonus (.eqRefl one) ((Common.congrSg hmp).eqTrans (sg_succ _))).eqTrans (monus_self one)

/-- Markov factor body for coordinate `j < r`:
`F_mgf(j, a, ⟨⟨B^*, q^*⟩, ⟨R, x⟩⟩) = (B^*)^{R Y(j, a, x)} · (q^*)^{R c(j, x) ∸ R Y(j, a, x)}`. -/
def coordMgfObs (Y : PTm 3) (c : PTm 2) : PTm 3 :=
  let bq := fstT (var 2)
  let rx := sndT (var 2)
  let BS := fstT bq
  let qS := sndT bq
  let R := fstT rx
  let x := sndT rx
  let yja := Syn.subst ![var 0, var 1, x] Y
  let cj := Syn.subst ![var 0, x] c
  pw BS (R * yja) * pw qS (monus (R * cj) (R * yja))

theorem coordMgfObs_at (Y : PTm 3) (c : PTm 2) (j a BS qS R x : PTm n) :
    Γ ⊢[PRAAx] inst3 (coordMgfObs Y c) j a (pairT (pairT BS qS) (pairT R x)) ≐
      pw BS (R * inst3 Y j a x) * pw qS (monus (R * inst2 c j x) (R * inst3 Y j a x)) := by
  let par := pairT (pairT BS qS) (pairT R x)
  have hy : Syn.subst ![j, a, par] (Syn.subst ![var 0, var 1, sndT (sndT (var 2))] Y) =
      inst3 Y j a (sndT (sndT par)) := by
    simp only [inst3, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hc : Syn.subst ![j, a, par] (Syn.subst ![var 0, sndT (sndT (var 2))] c) =
      inst2 c j (sndT (sndT par)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have h0 : inst3 (coordMgfObs Y c) j a par =
      pw (fstT (fstT par)) (fstT (sndT par) * inst3 Y j a (sndT (sndT par))) *
      pw (sndT (fstT par))
        (monus (fstT (sndT par) * inst2 c j (sndT (sndT par)))
          (fstT (sndT par) * inst3 Y j a (sndT (sndT par)))) := by
    simp only [coordMgfObs, inst3, PTm.subst_mul, PTm.subst_monus, subst_ap2, pw,
      subst_fstT, subst_sndT, Syn.subst_var, hy, hc]
    rfl
  rw [h0]
  have eBS : Γ ⊢[PRAAx] fstT (fstT par) ≐ BS := (fst_pair _ _).fstE
  have eqS : Γ ⊢[PRAAx] sndT (fstT par) ≐ qS := (fst_pair _ _).sndE
  have eR : Γ ⊢[PRAAx] fstT (sndT par) ≐ R := (snd_pair _ _).fstE
  have ex : Γ ⊢[PRAAx] sndT (sndT par) ≐ x := (snd_pair _ _).sndE
  have eY : Γ ⊢[PRAAx] inst3 Y j a (sndT (sndT par)) ≐ inst3 Y j a x := congrInst3 Y (.eqRefl j) (.eqRefl a) ex
  have ec : Γ ⊢[PRAAx] inst2 c j (sndT (sndT par)) ≐ inst2 c j x := congrInst2 c (.eqRefl j) ex
  exact congrMul
    (congrAp2 powF (congrMul eR eY) eBS)
    (congrAp2 powF (congrMonus (congrMul eR ec) (congrMul eR eY)) eqS)

/-- Lift a 3-variable family `w(j, a, x)` to ignore MGF auxiliary parameters:
`liftParam3 w (j, a, ⟨_, ⟨_, x⟩⟩) = w(j, a, x)`. -/
def liftParam3 (w : PTm 3) : PTm 3 :=
  Syn.subst ![var 0, var 1, sndT (sndT (var 2))] w

theorem liftParam3_at (w : PTm 3) (j a u v x : PTm n) :
    Γ ⊢[PRAAx] inst3 (liftParam3 w) j a (pairT u (pairT v x)) ≐ inst3 w j a x := by
  have hrw : inst3 (liftParam3 w) j a (pairT u (pairT v x)) =
      inst3 w j a (sndT (sndT (pairT u (pairT v x)))) := by
    simp only [liftParam3, inst3, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  rw [hrw]
  exact congrInst3 w (.eqRefl j) (.eqRefl a) (snd_pair _ _).sndE

/-- Per-coordinate ceiling mean + quadratic Bernstein proxy body
`mb_j = ceilDiv (R · S_j) W_j + ceilDiv (L₀ · p · S_j · c_j) W_j`,
viewed over `0 = j`, `1 = ⟨⟨p, q⟩, ⟨L₀, ⟨M, x⟩⟩⟩`. -/
def coordMeanProxyBody (w Y : PTm 3) (c : PTm 2) : PTm 2 :=
  let pq := fstT (var 1)
  let lmx := sndT (var 1)
  let p := fstT pq
  let q := sndT pq
  let L₀ := fstT lmx
  let mx := sndT lmx
  let M := fstT mx
  let x := sndT mx
  let R := q * L₀
  let Wj := ap2 (sumF (coordOutcomeBody w)) M (pairT (var 0) x)
  let Sj := ap2 (sumF (coordOutcomeBody (w * Y))) M (pairT (var 0) x)
  let cj := Syn.subst ![var 0, x] c
  ceilDiv (R * Sj) Wj + ceilDiv (L₀ * p * Sj * cj) Wj

theorem coordMeanProxyBody_at (w Y : PTm 3) (c : PTm 2) (j p q L₀ M x : PTm n) :
    let Wj := ap2 (sumF (coordOutcomeBody w)) M (pairT j x)
    let Sj := ap2 (sumF (coordOutcomeBody (w * Y))) M (pairT j x)
    let cj := inst2 c j x
    let R := q * L₀
    Γ ⊢[PRAAx] inst2 (coordMeanProxyBody w Y c) j (pairT (pairT p q) (pairT L₀ (pairT M x))) ≐
      ceilDiv (R * Sj) Wj + ceilDiv (L₀ * p * Sj * cj) Wj := by
  intro Wj Sj cj R
  let par := pairT (pairT p q) (pairT L₀ (pairT M x))
  have hc : Syn.subst ![j, par] (Syn.subst ![var 0, sndT (sndT (sndT (var 1)))] c) =
      inst2 c j (sndT (sndT (sndT par))) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have ep : Γ ⊢[PRAAx] fstT (fstT par) ≐ p := (fst_pair _ _).fstE
  have eq : Γ ⊢[PRAAx] sndT (fstT par) ≐ q := (fst_pair _ _).sndE
  have eL : Γ ⊢[PRAAx] fstT (sndT par) ≐ L₀ := (snd_pair _ _).fstE
  have eM : Γ ⊢[PRAAx] fstT (sndT (sndT par)) ≐ M := (snd_pair _ _).sndE.fstE
  have ex : Γ ⊢[PRAAx] sndT (sndT (sndT par)) ≐ x := (snd_pair _ _).sndE.sndE
  have eR : Γ ⊢[PRAAx] sndT (fstT par) * fstT (sndT par) ≐ R := congrMul eq eL
  have eWj : Γ ⊢[PRAAx] ap2 (sumF (coordOutcomeBody w)) (fstT (sndT (sndT par)))
      (pairT j (sndT (sndT (sndT par)))) ≐ Wj :=
    congrAp2 (sumF (coordOutcomeBody w)) eM (congrPairT (.eqRefl j) ex)
  have eSj : Γ ⊢[PRAAx] ap2 (sumF (coordOutcomeBody (w * Y))) (fstT (sndT (sndT par)))
      (pairT j (sndT (sndT (sndT par)))) ≐ Sj :=
    congrAp2 (sumF (coordOutcomeBody (w * Y))) eM (congrPairT (.eqRefl j) ex)
  have ecj : Γ ⊢[PRAAx] inst2 c j (sndT (sndT (sndT par))) ≐ cj := congrInst2 c (.eqRefl j) ex
  have hrw : inst2 (coordMeanProxyBody w Y c) j par =
      ceilDiv ((sndT (fstT par) * fstT (sndT par)) *
        ap2 (sumF (coordOutcomeBody (w * Y))) (fstT (sndT (sndT par))) (pairT j (sndT (sndT (sndT par)))))
        (ap2 (sumF (coordOutcomeBody w)) (fstT (sndT (sndT par))) (pairT j (sndT (sndT (sndT par))))) +
      ceilDiv (fstT (sndT par) * fstT (fstT par) *
        ap2 (sumF (coordOutcomeBody (w * Y))) (fstT (sndT (sndT par))) (pairT j (sndT (sndT (sndT par)))) *
        inst2 c j (sndT (sndT (sndT par))))
        (ap2 (sumF (coordOutcomeBody w)) (fstT (sndT (sndT par))) (pairT j (sndT (sndT (sndT par))))) := by
    simp only [coordMeanProxyBody, ceilDiv, inst2, PTm.subst_add, PTm.subst_mul, PTm.subst_pred,
      subst_ap2, quo, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, hc]
    rfl
  rw [hrw]
  exact congrAdd
    (congrAp2 quoF (congrAdd (congrMul eR eSj) (congrPred eWj)) eWj)
    (congrAp2 quoF (congrAdd (congrMul (congrMul (congrMul eL ep) eSj) ecj) (congrPred eWj)) eWj)

/-- **Product MGF bound across `r` non-identical independent coordinates**:
under `1 ≤ M`, `1 ≤ q`, `1 ≤ L₀`, `1 ≤ W_j`, `p · c(j) ≤ q`, and `0 ≤ Y(j, a) ≤ c(j)` for all
`j < r, a < M`, with `R = q · L₀`, `q^* = q · R`, `B^* = q^* + p`, `C = ∑_{j < r} c(j)`, and
`M_sum = ∑_{j < r} (⌈R S_j / W_j⌉ + ⌈L₀ p S_j c_j / W_j⌉)`:
`(∑_{t < M^r} P_r(t) · ∏_{j < r} F_mgf(j, dg_j t)) · (q^*)^{M_sum}`
`≤ (∏_{j < r} W_j) · (q^*)^{R C} · (B^*)^{M_sum}`. -/
theorem upward_mgf_product_bound (w Y : PTm 3) (c : PTm 2) (r M p q L₀ x : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le one q) (hL₀ : Γ ⊢[PRAAx] le one L₀)
    (hWj : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      le one (ap2 (sumF (coordOutcomeBody w)) (Syn.shift M) (pairT (var 0) (Syn.shift x)))))
    (hpc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      le (Syn.shift p * inst2 c (var 0) (Syn.shift x)) (Syn.shift q)))
    (hY : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
        le (inst3 Y (var 1) (var 0) (Syn.shift (Syn.shift x)))
          (inst2 c (var 1) (Syn.shift (Syn.shift x)))))) :
    let R := q * L₀
    let qS := q * R
    let BS := qS + p
    let mgfPar := pairT (pairT BS qS) (pairT R x)
    let mbPar := pairT (pairT p q) (pairT L₀ (pairT M x))
    let Msum := ap2 (sumF (coordMeanProxyBody w Y c)) r mbPar
    let C := ap2 (sumF c) r x
    Γ ⊢[PRAAx] le
      (ap2 (sumF (nonidWeightedProdBody (liftParam3 w) (coordMgfObs Y c))) (pw M r)
        (pairT r (pairT M mgfPar)) * pw qS Msum)
      (nonidTotalMass w r M x * pw qS (R * C) * pw BS Msum) := by
  intro R qS BS mgfPar mbPar Msum C
  have hexp := nonid_product_expect_prod (liftParam3 w) (coordMgfObs Y c) r M mgfPar hM1
  let P : Fm PTm (n + 1) :=
    le (ap2 (prodF (coordSumBody (liftParam3 w * coordMgfObs Y c))) (var 0) (Syn.shift (pairT M mgfPar)) *
        pw (Syn.shift qS) (ap2 (sumF (coordMeanProxyBody w Y c)) (var 0) (Syn.shift mbPar)))
      (ap2 (prodF (coordSumBody w)) (var 0) (Syn.shift (pairT M x)) *
        pw (Syn.shift qS) (Syn.shift R * ap2 (sumF c) (var 0) (Syn.shift x)) *
        pw (Syn.shift BS) (ap2 (sumF (coordMeanProxyBody w Y c)) (var 0) (Syn.shift mbPar)))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst r) := by
    refine qfIndUpTo r (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      have eL1 := prod_zero (Γ := Γ) (coordSumBody (liftParam3 w * coordMgfObs Y c)) (pairT M mgfPar)
      have eL2 : Γ ⊢[PRAAx] pw qS (ap2 (sumF (coordMeanProxyBody w Y c)) zero mbPar) ≐ one :=
        (congrAp2 powF (sum_zero _ _) (.eqRefl qS)).eqTrans (pw_zero qS)
      have eR1 := prod_zero (Γ := Γ) (coordSumBody w) (pairT M x)
      have eR2 : Γ ⊢[PRAAx] pw qS (R * ap2 (sumF c) zero x) ≐ one :=
        (congrAp2 powF ((congrMul (.eqRefl R) (sum_zero c x)).eqTrans (mul_zero R)) (.eqRefl qS)).eqTrans (pw_zero qS)
      have eR3 : Γ ⊢[PRAAx] pw BS (ap2 (sumF (coordMeanProxyBody w Y c)) zero mbPar) ≐ one :=
        (congrAp2 powF (sum_zero _ _) (.eqRefl BS)).eqTrans (pw_zero BS)
      ipra_le 0 with
        natEq eL1 * 𝔞 (pw qS (ap2 (sumF (coordMeanProxyBody w Y c)) zero mbPar)) + natEq eL2 -
        natEq eR1 * 𝔞 (pw qS (R * ap2 (sumF c) zero x)) * 𝔞 (pw BS (ap2 (sumF (coordMeanProxyBody w Y c)) zero mbPar)) -
        natEq eR2 * 𝔞 (pw BS (ap2 (sumF (coordMeanProxyBody w Y c)) zero mbPar)) - natEq eR3
    · simp only [P, subst_le, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, subst_ap2,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let j := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt j (Syn.shift r) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have hj : Δ ⊢[PRAAx] lt j (Syn.shift r) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hq' : Δ ⊢[PRAAx] le one (Syn.shift q) := by
        have hs := hq.shift; simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
        exact (hs.wk.wk : Δ ⊢[PRAAx] _)
      have hL₀' : Δ ⊢[PRAAx] le one (Syn.shift L₀) := by
        have hs := hL₀.shift; simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
        exact (hs.wk.wk : Δ ⊢[PRAAx] _)
      have hWj' : Δ ⊢[PRAAx] le one (ap2 (sumF (coordOutcomeBody w)) (Syn.shift M) (pairT j (Syn.shift x))) :=
        (hWj.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE hj
      have hpc' : Δ ⊢[PRAAx] le (Syn.shift p * inst2 c j (Syn.shift x)) (Syn.shift q) :=
        (hpc.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE hj
      have hYj : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
          le (inst2 (coordOutcomeBody Y) (var 0) (Syn.shift (pairT j (Syn.shift x))))
            (Syn.shift (inst2 c j (Syn.shift x)))) := by
        have hY_at := (hY.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE hj
        refine .allI (.impI ?_)
        let a := (var 0 : PTm (n + 1 + 1))
        let Δa : List (Fm PTm (n + 1 + 1)) := lt a (Syn.shift (Syn.shift M)) :: Δ.map Fm.shift
        have hYa_raw : Δa ⊢[PRAAx] le (inst3 Y (Syn.shift j) a (Syn.shift (Syn.shift x)))
            (inst2 c (Syn.shift j) (Syn.shift (Syn.shift x))) :=
          (hY_at.allOpen.wk : Δa ⊢[PRAAx] _).impE Prf.hyp0
        simp only [shift_pairT]
        have eco := coordOutcomeBody_at (Γ := Δa) Y a (Syn.shift j) (Syn.shift (Syn.shift x))
        have ec_s : Syn.shift (inst2 c j (Syn.shift x)) = inst2 c (Syn.shift j) (Syn.shift (Syn.shift x)) :=
          ProductPower.shift_inst2' c j (Syn.shift x)
        rw [ec_s]
        exact le_congr eco.eqSymm (.eqRefl _) hYa_raw
      have hsingle := bernoulli_mgf_single_coord (Γ := Δ)
        (coordOutcomeBody w) (coordOutcomeBody Y)
        (Syn.shift M) (inst2 c j (Syn.shift x)) (Syn.shift p) (Syn.shift q) (Syn.shift L₀)
        (pairT j (Syn.shift x)) hq' hL₀' hWj' hpc' hYj
      dsimp only [] at hsingle
      have hSj_eq : Δ ⊢[PRAAx]
          ap2 (sumF (mulBody (coordOutcomeBody w) (coordOutcomeBody Y))) (Syn.shift M) (pairT j (Syn.shift x)) ≐
          ap2 (sumF (coordOutcomeBody (w * Y))) (Syn.shift M) (pairT j (Syn.shift x)) := by
        refine sum_congr_bounded _ _ _ _ (Syn.shift M) (.allI (.impI ?_))
        let Δa : List (Fm PTm (n + 1 + 1)) := lt (var 0) (Syn.shift (Syn.shift M)) :: Δ.map Fm.shift
        change Δa ⊢[PRAAx] _
        simp only [shift_pairT, inst2_mulBody]
        have ew := coordOutcomeBody_at (Γ := Δa) w (var 0) (Syn.shift j) (Syn.shift (Syn.shift x))
        have ey := coordOutcomeBody_at (Γ := Δa) Y (var 0) (Syn.shift j) (Syn.shift (Syn.shift x))
        have ewy := coordOutcomeBody_at (Γ := Δa) (w * Y) (var 0) (Syn.shift j) (Syn.shift (Syn.shift x))
        have hmul3 : inst3 (w * Y) (Syn.shift j) (var 0) (Syn.shift (Syn.shift x)) =
            inst3 w (Syn.shift j) (var 0) (Syn.shift (Syn.shift x)) *
            inst3 Y (Syn.shift j) (var 0) (Syn.shift (Syn.shift x)) := by
          simp [inst3]
        rw [hmul3] at ewy
        exact (congrMul ew ey).eqTrans ewy.eqSymm
      have hmb_s : Syn.shift mbPar =
          pairT (pairT (Syn.shift p) (Syn.shift q)) (pairT (Syn.shift L₀) (pairT (Syn.shift M) (Syn.shift x))) := by
        simp [mbPar, Syn.shift]
      have hmb_eq : Δ ⊢[PRAAx]
          inst2 (coordMeanProxyBody w Y c) j (Syn.shift mbPar) ≐
          ceilDiv ((Syn.shift q * Syn.shift L₀) *
            ap2 (sumF (mulBody (coordOutcomeBody w) (coordOutcomeBody Y))) (Syn.shift M) (pairT j (Syn.shift x)))
            (ap2 (sumF (coordOutcomeBody w)) (Syn.shift M) (pairT j (Syn.shift x))) +
          ceilDiv (Syn.shift L₀ * Syn.shift p *
            ap2 (sumF (mulBody (coordOutcomeBody w) (coordOutcomeBody Y))) (Syn.shift M) (pairT j (Syn.shift x)) *
            inst2 c j (Syn.shift x))
            (ap2 (sumF (coordOutcomeBody w)) (Syn.shift M) (pairT j (Syn.shift x))) := by
        rw [hmb_s]
        refine (coordMeanProxyBody_at w Y c j (Syn.shift p) (Syn.shift q) (Syn.shift L₀) (Syn.shift M) (Syn.shift x)).eqTrans ?_
        exact congrAdd
          (congrAp2 quoF (congrAdd (congrMul (.eqRefl _) hSj_eq.eqSymm) (.eqRefl _)) (.eqRefl _))
          (congrAp2 quoF (congrAdd (congrMul (congrMul (.eqRefl _) hSj_eq.eqSymm) (.eqRefl _)) (.eqRefl _)) (.eqRefl _))
      have hmgfSum_eq : Δ ⊢[PRAAx]
          inst2 (coordSumBody (liftParam3 w * coordMgfObs Y c)) j (Syn.shift (pairT M mgfPar)) ≐
          ap2 (sumF (singleMgfBody (coordOutcomeBody w) (coordOutcomeBody Y))) (Syn.shift M)
            (pairT (pairT (Syn.shift BS) (Syn.shift qS))
              (pairT (pairT (Syn.shift R) (inst2 c j (Syn.shift x))) (pairT j (Syn.shift x)))) := by
        simp only [shift_pairT]
        refine (coordSumBody_at _ j (Syn.shift M) (Syn.shift mgfPar)).eqTrans ?_
        refine sum_congr_bounded _ _ _ _ (Syn.shift M) (.allI (.impI ?_))
        let a := (var 0 : PTm (n + 1 + 1))
        let Δa : List (Fm PTm (n + 1 + 1)) := lt a (Syn.shift (Syn.shift M)) :: Δ.map Fm.shift
        change Δa ⊢[PRAAx] _
        simp only [shift_pairT]
        have hmp_s : Syn.shift (Syn.shift mgfPar) =
            pairT (pairT (Syn.shift (Syn.shift BS)) (Syn.shift (Syn.shift qS)))
              (pairT (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift x))) := by
          simp [mgfPar, Syn.shift]
        rw [hmp_s]
        let mp2 := pairT (pairT (Syn.shift (Syn.shift BS)) (Syn.shift (Syn.shift qS)))
          (pairT (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift x)))
        have eL1 := coordOutcomeBody_at (Γ := Δa) (liftParam3 w * coordMgfObs Y c) a (Syn.shift j) mp2
        have hmul3 : inst3 (liftParam3 w * coordMgfObs Y c) (Syn.shift j) a mp2 =
            inst3 (liftParam3 w) (Syn.shift j) a mp2 *
            inst3 (coordMgfObs Y c) (Syn.shift j) a mp2 := by
          simp [inst3]
        rw [hmul3] at eL1
        have eLw := liftParam3_at (Γ := Δa) w (Syn.shift j) a
          (pairT (Syn.shift (Syn.shift BS)) (Syn.shift (Syn.shift qS)))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift x))
        have eLm := coordMgfObs_at (Γ := Δa) Y c (Syn.shift j) a
          (Syn.shift (Syn.shift BS)) (Syn.shift (Syn.shift qS))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift x))
        have hc_s : Syn.shift (inst2 c j (Syn.shift x)) = inst2 c (Syn.shift j) (Syn.shift (Syn.shift x)) :=
          ProductPower.shift_inst2' c j (Syn.shift x)
        rw [hc_s]
        have eR1 := singleMgfBody_at (Γ := Δa) (coordOutcomeBody w) (coordOutcomeBody Y) a
          (Syn.shift (Syn.shift BS)) (Syn.shift (Syn.shift qS))
          (Syn.shift (Syn.shift R)) (inst2 c (Syn.shift j) (Syn.shift (Syn.shift x)))
          (pairT (Syn.shift j) (Syn.shift (Syn.shift x)))
        have eRw := coordOutcomeBody_at (Γ := Δa) w a (Syn.shift j) (Syn.shift (Syn.shift x))
        have eRy := coordOutcomeBody_at (Γ := Δa) Y a (Syn.shift j) (Syn.shift (Syn.shift x))
        exact (eL1.eqTrans (congrMul eLw eLm)).eqTrans
          (eR1.eqTrans (congrMul eRw
            (congrMul (congrAp2 powF (congrMul (.eqRefl _) eRy) (.eqRefl _))
              (congrAp2 powF (congrMonus (.eqRefl _) (congrMul (.eqRefl _) eRy)) (.eqRefl _))))).eqSymm
      have hR_def : Syn.shift R = Syn.shift q * Syn.shift L₀ := by simp [R, Syn.shift]
      have hqS_def : Syn.shift qS = Syn.shift q * (Syn.shift q * Syn.shift L₀) := by simp [qS, R, Syn.shift]
      have hBS_def : Syn.shift BS = Syn.shift q * (Syn.shift q * Syn.shift L₀) + Syn.shift p := by simp [BS, qS, R, Syn.shift]
      rw [← hBS_def] at hsingle
      rw [← hqS_def] at hsingle
      rw [← hR_def] at hsingle hmb_eq
      have hcoord_j : Δ ⊢[PRAAx]
          le (inst2 (coordSumBody (liftParam3 w * coordMgfObs Y c)) j (Syn.shift (pairT M mgfPar)) *
              pw (Syn.shift qS) (inst2 (coordMeanProxyBody w Y c) j (Syn.shift mbPar)))
            (inst2 (coordSumBody w) j (Syn.shift (pairT M x)) *
              pw (Syn.shift qS) (Syn.shift R * inst2 c j (Syn.shift x)) *
              pw (Syn.shift BS) (inst2 (coordMeanProxyBody w Y c) j (Syn.shift mbPar))) := by
        have eW_at : Δ ⊢[PRAAx] inst2 (coordSumBody w) j (Syn.shift (pairT M x)) ≐
            ap2 (sumF (coordOutcomeBody w)) (Syn.shift M) (pairT j (Syn.shift x)) := by
          simp only [shift_pairT]; exact coordSumBody_at w j (Syn.shift M) (Syn.shift x)
        exact le_congr
          (congrMul hmgfSum_eq (congrAp2 powF hmb_eq (.eqRefl _))).eqSymm
          (congrMul (congrMul eW_at (.eqRefl _)) (congrAp2 powF hmb_eq (.eqRefl _))).eqSymm
          hsingle
      have eLp := Probability.ProductReplacement.prod_succ' (Γ := Δ) (coordSumBody (liftParam3 w * coordMgfObs Y c)) j (Syn.shift (pairT M mgfPar))
      have eLmb : Δ ⊢[PRAAx]
          pw (Syn.shift qS) (ap2 (sumF (coordMeanProxyBody w Y c)) (succ j) (Syn.shift mbPar)) ≐
          pw (Syn.shift qS) (ap2 (sumF (coordMeanProxyBody w Y c)) j (Syn.shift mbPar)) *
            pw (Syn.shift qS) (inst2 (coordMeanProxyBody w Y c) j (Syn.shift mbPar)) :=
        (congrAp2 powF (sum_succ' _ j (Syn.shift mbPar)) (.eqRefl _)).eqTrans (pw_add _ _ _)
      have eRp := Probability.ProductReplacement.prod_succ' (Γ := Δ) (coordSumBody w) j (Syn.shift (pairT M x))
      have eRc : Δ ⊢[PRAAx]
          pw (Syn.shift qS) (Syn.shift R * ap2 (sumF c) (succ j) (Syn.shift x)) ≐
          pw (Syn.shift qS) (Syn.shift R * ap2 (sumF c) j (Syn.shift x)) *
            pw (Syn.shift qS) (Syn.shift R * inst2 c j (Syn.shift x)) :=
        (congrAp2 powF ((congrMul (.eqRefl _) (sum_succ' c j (Syn.shift x))).eqTrans (mul_add _ _ _))
          (.eqRefl _)).eqTrans (pw_add _ _ _)
      have eRmb : Δ ⊢[PRAAx]
          pw (Syn.shift BS) (ap2 (sumF (coordMeanProxyBody w Y c)) (succ j) (Syn.shift mbPar)) ≐
          pw (Syn.shift BS) (ap2 (sumF (coordMeanProxyBody w Y c)) j (Syn.shift mbPar)) *
            pw (Syn.shift BS) (inst2 (coordMeanProxyBody w Y c) j (Syn.shift mbPar)) :=
        (congrAp2 powF (sum_succ' _ j (Syn.shift mbPar)) (.eqRefl _)).eqTrans (pw_add _ _ _)
      ipra_le sl ih *
          (𝔞 (inst2 (coordSumBody (liftParam3 w * coordMgfObs Y c)) j (Syn.shift (pairT M mgfPar))) *
            𝔞 (pw (Syn.shift qS) (inst2 (coordMeanProxyBody w Y c) j (Syn.shift mbPar)))) +
        (𝔞 (ap2 (prodF (coordSumBody w)) j (Syn.shift (pairT M x))) *
          𝔞 (pw (Syn.shift qS) (Syn.shift R * ap2 (sumF c) j (Syn.shift x))) *
          𝔞 (pw (Syn.shift BS) (ap2 (sumF (coordMeanProxyBody w Y c)) j (Syn.shift mbPar)))) * sl hcoord_j with
        -natEq eLp * 𝔞 (pw (Syn.shift qS) (ap2 (sumF (coordMeanProxyBody w Y c)) (succ j) (Syn.shift mbPar))) -
        (𝔞 (ap2 (prodF (coordSumBody (liftParam3 w * coordMgfObs Y c))) j (Syn.shift (pairT M mgfPar))) *
          𝔞 (inst2 (coordSumBody (liftParam3 w * coordMgfObs Y c)) j (Syn.shift (pairT M mgfPar)))) * natEq eLmb +
        natEq eRp * 𝔞 (pw (Syn.shift qS) (Syn.shift R * ap2 (sumF c) (succ j) (Syn.shift x))) *
          𝔞 (pw (Syn.shift BS) (ap2 (sumF (coordMeanProxyBody w Y c)) (succ j) (Syn.shift mbPar))) +
        (𝔞 (ap2 (prodF (coordSumBody w)) j (Syn.shift (pairT M x))) *
          𝔞 (inst2 (coordSumBody w) j (Syn.shift (pairT M x)))) * natEq eRc *
          𝔞 (pw (Syn.shift BS) (ap2 (sumF (coordMeanProxyBody w Y c)) (succ j) (Syn.shift mbPar))) +
        (𝔞 (ap2 (prodF (coordSumBody w)) j (Syn.shift (pairT M x))) *
          𝔞 (inst2 (coordSumBody w) j (Syn.shift (pairT M x))) *
          𝔞 (pw (Syn.shift qS) (Syn.shift R * ap2 (sumF c) j (Syn.shift x))) *
          𝔞 (pw (Syn.shift qS) (Syn.shift R * inst2 c j (Syn.shift x)))) * natEq eRmb
  simp only [P, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at main
  exact le_congr (congrMul hexp.eqSymm (.eqRefl _)) (.eqRefl _) main

/-- Outcome-level factorization of `nonidProdObs (coordMgfObs Y c)` and sum cap `S(t) ≤ C`:
for every outcome `t`, `nonidSumObs Y r t M x ≤ ap2 (sumF c) r x` and
`nonidProdObs (coordMgfObs Y c) r t M mgfPar ≐ (B^*)^{R S(t)} · (q^*)^{R C - R S(t)}`. -/
theorem nonid_outcome_mgf_factor (Y : PTm 3) (c : PTm 2) (r t M BS qS R x : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M)
    (hY : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
        le (inst3 Y (var 1) (var 0) (Syn.shift (Syn.shift x)))
          (inst2 c (var 1) (Syn.shift (Syn.shift x)))))) :
    let mgfPar := pairT (pairT BS qS) (pairT R x)
    let St := nonidSumObs Y r t M x
    let C := ap2 (sumF c) r x
    Γ ⊢[PRAAx] le St C ⋏
      (nonidProdObs (coordMgfObs Y c) r t M mgfPar ≐
        pw BS (R * St) * pw qS (monus (R * C) (R * St))) := by
  intro mgfPar St C
  have hM : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le hM1
  let P : Fm PTm (n + 1) :=
    le (ap2 (sumF (nonidDigitBody Y)) (var 0) (Syn.shift (pairT t (pairT M x))))
      (ap2 (sumF c) (var 0) (Syn.shift x)) ⋏
    (ap2 (prodF (nonidDigitBody (coordMgfObs Y c))) (var 0) (Syn.shift (pairT t (pairT M mgfPar))) ≐
      pw (Syn.shift BS) (Syn.shift R * ap2 (sumF (nonidDigitBody Y)) (var 0) (Syn.shift (pairT t (pairT M x)))) *
      pw (Syn.shift qS)
        (monus (Syn.shift R * ap2 (sumF c) (var 0) (Syn.shift x))
          (Syn.shift R * ap2 (sumF (nonidDigitBody Y)) (var 0) (Syn.shift (pairT t (pairT M x))))))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst r) := by
    refine qfIndUpTo r ⟨le_QF _ _, trivial⟩ ?_ ?_
    · simp only [P, Fm.subst_and, subst_le, Fm.subst_eq, subst_ap2, PTm.subst_mul, PTm.subst_monus,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have es1 := sum_zero (Γ := Γ) (nonidDigitBody Y) (pairT t (pairT M x))
      have es2 := sum_zero (Γ := Γ) c x
      have ep := prod_zero (Γ := Γ) (nonidDigitBody (coordMgfObs Y c)) (pairT t (pairT M mgfPar))
      have eR1 : Γ ⊢[PRAAx] pw BS (R * ap2 (sumF (nonidDigitBody Y)) zero (pairT t (pairT M x))) ≐ one :=
        (congrAp2 powF ((congrMul (.eqRefl R) es1).eqTrans (mul_zero R)) (.eqRefl BS)).eqTrans (pw_zero BS)
      have eR2 : Γ ⊢[PRAAx] pw qS (monus (R * ap2 (sumF c) zero x)
          (R * ap2 (sumF (nonidDigitBody Y)) zero (pairT t (pairT M x)))) ≐ one :=
        (congrAp2 powF
          ((congrMonus ((congrMul (.eqRefl R) es2).eqTrans (mul_zero R))
            ((congrMul (.eqRefl R) es1).eqTrans (mul_zero R))).eqTrans (monus_zero zero))
          (.eqRefl qS)).eqTrans (pw_zero qS)
      refine .andI (le_congr es1.eqSymm es2.eqSymm (le_refl zero)) ?_
      ipra_lc natEq ep - natEq eR1 * 𝔞 (pw qS (monus (R * ap2 (sumF c) zero x)
        (R * ap2 (sumF (nonidDigitBody Y)) zero (pairT t (pairT M x))))) - natEq eR2
    · simp only [P, Fm.subst_and, subst_le, Fm.subst_eq, subst_ap2, PTm.subst_mul, PTm.subst_monus,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let j := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt j (Syn.shift r) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have hj : Δ ⊢[PRAAx] lt j (Syn.shift r) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hM' : Δ ⊢[PRAAx] Syn.shift M ≐ succ (pred (Syn.shift M)) := by
        have hs := hM.shift
        simp only [Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_succ, PTm.subst_pred] at hs
        exact (hs.wk.wk : Δ ⊢[PRAAx] _)
      have hdg_lt : Δ ⊢[PRAAx] lt (dg (Syn.shift M) j (Syn.shift t)) (Syn.shift M) :=
        ProductPower.rem_lt'' hM' _
      have hY_j := (hY.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE hj
      have hY_at : Δ ⊢[PRAAx] le (inst3 Y j (dg (Syn.shift M) j (Syn.shift t)) (Syn.shift x))
          (inst2 c j (Syn.shift x)) := by
        have h1 := Prf.allE (dg (Syn.shift M) j (Syn.shift t)) hY_j
        simp only [Fm.subst_imp, subst_lt, subst_le, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift] at h1
        have hrwY : Syn.subst (Syn.inst (dg (Syn.shift M) j (Syn.shift t)))
            (inst3 Y (var 1) (var 0) (Syn.shift (Syn.shift x))) =
            inst3 Y j (dg (Syn.shift M) j (Syn.shift t)) (Syn.shift x) := by
          simp only [inst3, Syn.subst_subst]
          congr 1; funext k; fin_cases k <;> simp [j, Syn.inst_zero, Syn.subst_inst_shift]
        have hrwc : Syn.subst (Syn.inst (dg (Syn.shift M) j (Syn.shift t)))
            (inst2 c (var 1) (Syn.shift (Syn.shift x))) =
            inst2 c j (Syn.shift x) := by
          simp only [inst2, Syn.subst_subst]
          congr 1; funext k; fin_cases k <;> simp [j, Syn.inst_zero, Syn.subst_inst_shift]
        rw [hrwY, hrwc] at h1
        exact h1.impE hdg_lt
      have eSj := sum_succ' (Γ := Δ) (nonidDigitBody Y) j (Syn.shift (pairT t (pairT M x)))
      have eY_dig : Δ ⊢[PRAAx] inst2 (nonidDigitBody Y) j (Syn.shift (pairT t (pairT M x))) ≐
          inst3 Y j (dg (Syn.shift M) j (Syn.shift t)) (Syn.shift x) := by
        simp only [shift_pairT]
        exact nonidDigitBody_at Y j (Syn.shift t) (Syn.shift M) (Syn.shift x)
      have eCj := sum_succ' (Γ := Δ) c j (Syn.shift x)
      have hle_next : Δ ⊢[PRAAx]
          le (ap2 (sumF (nonidDigitBody Y)) (succ j) (Syn.shift (pairT t (pairT M x))))
            (ap2 (sumF c) (succ j) (Syn.shift x)) := by
        ipra_le sl ih.andE₁ + sl hY_at with natEq eSj + natEq eY_dig - natEq eCj
      refine .andI hle_next ?_
      have ePj := Probability.ProductReplacement.prod_succ' (Γ := Δ) (nonidDigitBody (coordMgfObs Y c)) j (Syn.shift (pairT t (pairT M mgfPar)))
      have eMgf_dig : Δ ⊢[PRAAx]
          inst2 (nonidDigitBody (coordMgfObs Y c)) j (Syn.shift (pairT t (pairT M mgfPar))) ≐
          pw (Syn.shift BS) (Syn.shift R * inst3 Y j (dg (Syn.shift M) j (Syn.shift t)) (Syn.shift x)) *
          pw (Syn.shift qS)
            (monus (Syn.shift R * inst2 c j (Syn.shift x))
              (Syn.shift R * inst3 Y j (dg (Syn.shift M) j (Syn.shift t)) (Syn.shift x))) := by
        have hmp_s : Syn.shift (pairT t (pairT M mgfPar)) =
            pairT (Syn.shift t) (pairT (Syn.shift M)
              (pairT (pairT (Syn.shift BS) (Syn.shift qS)) (pairT (Syn.shift R) (Syn.shift x)))) := by
          simp [mgfPar, Syn.shift]
        rw [hmp_s]
        exact (nonidDigitBody_at (coordMgfObs Y c) j (Syn.shift t) (Syn.shift M) _).eqTrans
          (coordMgfObs_at Y c j (dg (Syn.shift M) j (Syn.shift t))
            (Syn.shift BS) (Syn.shift qS) (Syn.shift R) (Syn.shift x))
      have emon1 := eq_add_of_le (mul_le_mul_left (Syn.shift R) ih.andE₁)
      have emon2 := eq_add_of_le (mul_le_mul_left (Syn.shift R) hY_at)
      have emon3 := eq_add_of_le (mul_le_mul_left (Syn.shift R) hle_next)
      let d1 := monus (Syn.shift R * ap2 (sumF c) j (Syn.shift x))
        (Syn.shift R * ap2 (sumF (nonidDigitBody Y)) j (Syn.shift (pairT t (pairT M x))))
      let d2 := monus (Syn.shift R * inst2 c j (Syn.shift x))
        (Syn.shift R * inst3 Y j (dg (Syn.shift M) j (Syn.shift t)) (Syn.shift x))
      let d3 := monus (Syn.shift R * ap2 (sumF c) (succ j) (Syn.shift x))
        (Syn.shift R * ap2 (sumF (nonidDigitBody Y)) (succ j) (Syn.shift (pairT t (pairT M x))))
      have ed_sum : Δ ⊢[PRAAx] d1 + d2 ≐ d3 := by
        have hadd_eq : Δ ⊢[PRAAx]
            Syn.shift R * ap2 (sumF (nonidDigitBody Y)) (succ j) (Syn.shift (pairT t (pairT M x))) + (d1 + d2) ≐
            Syn.shift R * ap2 (sumF (nonidDigitBody Y)) (succ j) (Syn.shift (pairT t (pairT M x))) + d3 := by
          ipra_lc -natEq emon1 - natEq emon2 + natEq emon3 +
            𝔞 (Syn.shift R) * (natEq eSj + natEq eY_dig - natEq eCj)
        exact add_left_cancel hadd_eq
      have eBS_add : Δ ⊢[PRAAx]
          pw (Syn.shift BS) (Syn.shift R * ap2 (sumF (nonidDigitBody Y)) j (Syn.shift (pairT t (pairT M x)))) *
            pw (Syn.shift BS) (Syn.shift R * inst3 Y j (dg (Syn.shift M) j (Syn.shift t)) (Syn.shift x)) ≐
          pw (Syn.shift BS) (Syn.shift R * ap2 (sumF (nonidDigitBody Y)) (succ j) (Syn.shift (pairT t (pairT M x)))) := by
        have hexp_eq : Δ ⊢[PRAAx]
            Syn.shift R * ap2 (sumF (nonidDigitBody Y)) j (Syn.shift (pairT t (pairT M x))) +
              Syn.shift R * inst3 Y j (dg (Syn.shift M) j (Syn.shift t)) (Syn.shift x) ≐
            Syn.shift R * ap2 (sumF (nonidDigitBody Y)) (succ j) (Syn.shift (pairT t (pairT M x))) := by
          ipra_lc -𝔞 (Syn.shift R) * (natEq eSj + natEq eY_dig)
        exact (pw_add (Syn.shift BS) _ _).eqSymm.eqTrans (congrAp2 powF hexp_eq (.eqRefl _))
      have eqS_add : Δ ⊢[PRAAx] pw (Syn.shift qS) d1 * pw (Syn.shift qS) d2 ≐ pw (Syn.shift qS) d3 :=
        (pw_add (Syn.shift qS) d1 d2).eqSymm.eqTrans (congrAp2 powF ed_sum (.eqRefl _))
      ipra_lc natEq ePj +
        natEq ih.andE₂ * 𝔞 (inst2 (nonidDigitBody (coordMgfObs Y c)) j (Syn.shift (pairT t (pairT M mgfPar)))) +
        (𝔞 (pw (Syn.shift BS) (Syn.shift R * ap2 (sumF (nonidDigitBody Y)) j (Syn.shift (pairT t (pairT M x))))) *
          𝔞 (pw (Syn.shift qS) d1)) * natEq eMgf_dig +
        (𝔞 (pw (Syn.shift qS) d1) * 𝔞 (pw (Syn.shift qS) d2)) * natEq eBS_add +
        𝔞 (pw (Syn.shift BS) (Syn.shift R * ap2 (sumF (nonidDigitBody Y)) (succ j) (Syn.shift (pairT t (pairT M x))))) *
          natEq eqS_add
  simp only [P, Fm.subst_and, subst_le, Fm.subst_eq, subst_ap2, PTm.subst_mul, PTm.subst_monus,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main

private theorem shift_bound_all2 (Y : PTm 3) (c : PTm 2) (r M x : PTm n)
    (hY : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
        le (inst3 Y (var 1) (var 0) (Syn.shift (Syn.shift x)))
          (inst2 c (var 1) (Syn.shift (Syn.shift x)))))) :
    Γ.map Fm.shift ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift M))) ⟶
        le (inst3 Y (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift x))))
          (inst2 c (var 1) (Syn.shift (Syn.shift (Syn.shift x)))))) := by
  let σ0 : Fin n → PTm (n + 1) := fun i => var i.succ
  have hs : Γ.map Fm.shift ⊢[PRAAx] (Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
        le (inst3 Y (var 1) (var 0) (Syn.shift (Syn.shift x)))
          (inst2 c (var 1) (Syn.shift (Syn.shift x)))))).subst σ0 := hY.shift
  simp only [Fm.subst_all, Fm.subst_imp, subst_lt, subst_le] at hs
  have hr : Syn.subst (Syn.up σ0) (Syn.shift r) = Syn.shift (Syn.shift r) := by
    simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
  have hM : Syn.subst (Syn.up (Syn.up σ0)) (Syn.shift (Syn.shift M)) =
      Syn.shift (Syn.shift (Syn.shift M)) := by
    simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
  have hv0_1 : Syn.subst (Syn.up σ0) (var 0) = (var 0 : PTm (n + 1 + 1)) := rfl
  have hv0_2 : Syn.subst (Syn.up (Syn.up σ0)) (var 0) = (var 0 : PTm (n + 1 + 1 + 1)) := rfl
  have hY_eq : Syn.subst (Syn.up (Syn.up σ0)) (inst3 Y (var 1) (var 0) (Syn.shift (Syn.shift x))) =
      inst3 Y (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift x))) := by
    simp only [inst3, Syn.subst_subst]
    congr 1; funext k; fin_cases k
    · rfl
    · rfl
    · simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
  have hc_eq : Syn.subst (Syn.up (Syn.up σ0)) (inst2 c (var 1) (Syn.shift (Syn.shift x))) =
      inst2 c (var 1) (Syn.shift (Syn.shift (Syn.shift x))) := by
    simp only [inst2, Syn.subst_subst]
    congr 1; funext k; fin_cases k
    · rfl
    · simp [σ0, Syn.shift, Syn.up, Syn.subst_subst]
  rw [hr, hM, hv0_1, hv0_2, hY_eq, hc_eq] at hs
  exact hs

/-- Outcome-level upward tail indicator weighted by `P_r(t)`:
`P_r(t) · [thresh ≤ R · ∑_{j < r} Y(j, dg_j t, x)]`,
over `0 = t`, `1 = ⟨⟨thresh, R⟩, ⟨r, ⟨M, x⟩⟩⟩`. -/
def upwardTailBody (w Y : PTm 3) : PTm 2 :=
  let tr := fstT (var 1)
  let rmx := sndT (var 1)
  let thresh := fstT tr
  let R := sndT tr
  let r := fstT rmx
  let mx := sndT rmx
  ap2 (prodF (nonidDigitBody w)) r (pairT (var 0) mx) *
    leInd thresh (R * ap2 (sumF (nonidDigitBody Y)) r (pairT (var 0) mx))

theorem upwardTailBody_at (w Y : PTm 3) (t thresh R r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (upwardTailBody w Y) t (pairT (pairT thresh R) (pairT r (pairT M x))) ≐
      nonidWeight w r t M x * leInd thresh (R * nonidSumObs Y r t M x) := by
  let par := pairT (pairT thresh R) (pairT r (pairT M x))
  have hrw : inst2 (upwardTailBody w Y) t par =
      ap2 (prodF (nonidDigitBody w)) (fstT (sndT par)) (pairT t (sndT (sndT par))) *
      leInd (fstT (fstT par))
        (sndT (fstT par) * ap2 (sumF (nonidDigitBody Y)) (fstT (sndT par)) (pairT t (sndT (sndT par)))) := by
    simp [upwardTailBody, leInd, sg, inst2]
  rw [hrw]
  have eth : Γ ⊢[PRAAx] fstT (fstT par) ≐ thresh := (fst_pair _ _).fstE
  have eR : Γ ⊢[PRAAx] sndT (fstT par) ≐ R := (fst_pair _ _).sndE
  have er : Γ ⊢[PRAAx] fstT (sndT par) ≐ r := (snd_pair _ _).fstE
  have emx : Γ ⊢[PRAAx] sndT (sndT par) ≐ pairT M x := (snd_pair _ _).sndE
  have eW : Γ ⊢[PRAAx] ap2 (prodF (nonidDigitBody w)) (fstT (sndT par)) (pairT t (sndT (sndT par))) ≐
      nonidWeight w r t M x :=
    congrAp2 (prodF (nonidDigitBody w)) er (congrPairT (.eqRefl t) emx)
  have eS : Γ ⊢[PRAAx] ap2 (sumF (nonidDigitBody Y)) (fstT (sndT par)) (pairT t (sndT (sndT par))) ≐
      nonidSumObs Y r t M x :=
    congrAp2 (sumF (nonidDigitBody Y)) er (congrPairT (.eqRefl t) emx)
  exact congrMul eW
    (congrMonus (.eqRefl one) (Common.congrSg (congrMonus eth (congrMul eR eS))))

/-- **`exp`-Free `2^{-K}` Upward Exponential Bernstein–Hoeffding Concentration**:
for non-identically distributed independent coordinates `j < r` on outcomes `a < M` (`1 ≤ M`),
with `1 ≤ W_j`, `0 ≤ Y(j, a) ≤ c(j)`, `1 ≤ p`, `1 ≤ q`, `1 ≤ L₀`, `p · c(j) ≤ q`,
`R = q · L₀`, `q^* = q · R`, `M_sum = ∑_{j < r} (⌈R S_j / W_j⌉ + ⌈L₀ p S_j c_j / W_j⌉)`, and
`K · (⌊q^* / p⌋ + 1) ≤ E`:
`2^K · ∑_{t < M^r} P_r(t) · [M_sum + E ≤ R · ∑_{j < r} Y(j, dg_j t)] ≤ ∏_{j < r} W_j`. -/
theorem upward_exponential_concentration (w Y : PTm 3) (c : PTm 2)
    (r M p q L₀ K E x : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hL₀ : Γ ⊢[PRAAx] le one L₀)
    (hWj : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      le one (ap2 (sumF (coordOutcomeBody w)) (Syn.shift M) (pairT (var 0) (Syn.shift x)))))
    (hpc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      le (Syn.shift p * inst2 c (var 0) (Syn.shift x)) (Syn.shift q)))
    (hY : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
        le (inst3 Y (var 1) (var 0) (Syn.shift (Syn.shift x)))
          (inst2 c (var 1) (Syn.shift (Syn.shift x))))))
    (hKE : Γ ⊢[PRAAx] le (K * (quo (q * (q * L₀)) p + one)) E) :
    let R := q * L₀
    let mbPar := pairT (pairT p q) (pairT L₀ (pairT M x))
    let Msum := ap2 (sumF (coordMeanProxyBody w Y c)) r mbPar
    let tailPar := pairT (pairT (Msum + E) R) (pairT r (pairT M x))
    Γ ⊢[PRAAx] le (pw two K * ap2 (sumF (upwardTailBody w Y)) (pw M r) tailPar)
      (nonidTotalMass w r M x) := by
  intro R mbPar Msum tailPar
  let qS := q * R
  let BS := qS + p
  let C := ap2 (sumF c) r x
  let mgfPar := pairT (pairT BS qS) (pairT R x)
  let thresh := Msum + E
  have hR1 : Γ ⊢[PRAAx] le one R := Common.one_le_mul q L₀ hq hL₀
  have hqS1 : Γ ⊢[PRAAx] le one qS := Common.one_le_mul q R hq hR1
  have hBS1 : Γ ⊢[PRAAx] le one BS := le_trans hqS1 (le_add_right qS p)
  have hmgf_prod := upward_mgf_product_bound w Y c r M p q L₀ x hM1 hq hL₀ hWj hpc hY
  have hexp2 := bernoulli_exp_two_pow qS p K E hp hKE
  ipra_cases (lt_or_le (R * C) thresh) as [hgt, hle] with
    [hM1, hY, hqS1, hBS1, hmgf_prod, hexp2]
  · -- Impossible tail (`R * C < thresh`): every outcome has `R * S(t) ≤ R * C < thresh`, so tail sum = `0`:
    let Δ0 : List (Fm PTm n) := lt (R * C) thresh :: Γ
    change Δ0 ⊢[PRAAx] _
    have hzero : Δ0 ⊢[PRAAx] ap2 (sumF (upwardTailBody w Y)) (pw M r) tailPar ≐ zero := by
      refine sum_zero_of_bounded (upwardTailBody w Y) tailPar (pw M r) (.allI (.impI ?_))
      let t := (var 0 : PTm (n + 1))
      let Δt : List (Fm PTm (n + 1)) := lt t (Syn.shift (pw M r)) :: Δ0.map Fm.shift
      change Δt ⊢[PRAAx] _
      have hM1' : Δt ⊢[PRAAx] le one (Syn.shift M) := by
        have hs := hM1.shift
        simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
        exact (hs.wk : Δt ⊢[PRAAx] _)
      have hY' := (shift_bound_all2 (Γ := Δ0) Y c r M x hY).wk
        (ψ := lt t (Syn.shift (pw M r)))
      have hout := nonid_outcome_mgf_factor (Γ := Δt) Y c (Syn.shift r) t (Syn.shift M)
        (Syn.shift BS) (Syn.shift qS) (Syn.shift R) (Syn.shift x) hM1' hY'
      have hRC_lt : Δt ⊢[PRAAx] lt (Syn.shift R * ap2 (sumF c) (Syn.shift r) (Syn.shift x)) (Syn.shift thresh) := by
        have hs := hgt.shift
        have hC_s : Syn.shift C = ap2 (sumF c) (Syn.shift r) (Syn.shift x) := by simp [C, Syn.shift]
        simp only [Fm.shift, subst_lt] at hs
        have h1 : Δt ⊢[PRAAx] lt (Syn.shift (R * C)) (Syn.shift thresh) := hs.wk
        simp only [PTm.subst_mul, Syn.shift] at h1
        have h2 : Δt ⊢[PRAAx] lt (Syn.shift R * Syn.shift C) (Syn.shift thresh) := h1
        rw [hC_s] at h2
        exact h2
      have hRS_lt : Δt ⊢[PRAAx] lt (Syn.shift R * nonidSumObs Y (Syn.shift r) t (Syn.shift M) (Syn.shift x))
          (Syn.shift thresh) :=
        lt_of_le_of_lt (mul_le_mul_left (Syn.shift R) hout.andE₁) hRC_lt
      have hind0 : Δt ⊢[PRAAx] leInd (Syn.shift thresh)
          (Syn.shift R * nonidSumObs Y (Syn.shift r) t (Syn.shift M) (Syn.shift x)) ≐ zero :=
        leInd_of_gt hRS_lt
      have htp_s : Syn.shift tailPar =
          pairT (pairT (Syn.shift thresh) (Syn.shift R))
            (pairT (Syn.shift r) (pairT (Syn.shift M) (Syn.shift x))) := by
        simp [tailPar, thresh, Syn.shift]
      rw [htp_s]
      exact (upwardTailBody_at w Y t (Syn.shift thresh) (Syn.shift R) (Syn.shift r) (Syn.shift M) (Syn.shift x)).eqTrans
        ((congrMul (.eqRefl _) hind0).eqTrans (mul_zero _))
    exact le_congr ((congrMul (.eqRefl _) hzero).eqTrans (mul_zero _)).eqSymm (.eqRefl _) (zero_le _)
  · -- Non-vacuous tail (`thresh ≤ R * C`): Markov's inequality + `upward_mgf_product_bound` + `bernoulli_exp_two_pow`:
    let Δ : List (Fm PTm n) := le thresh (R * C) :: Γ
    change Δ ⊢[PRAAx] _
    let markovFactor := pw BS thresh * pw qS (monus (R * C) thresh)
    -- Prove `markovFactor * TailSum ≤ MGF_Total` by direct `qfIndUpTo (pw M r)`:
    have hmarkov : Δ ⊢[PRAAx]
        le (markovFactor * ap2 (sumF (upwardTailBody w Y)) (pw M r) tailPar)
          (ap2 (sumF (nonidWeightedProdBody (liftParam3 w) (coordMgfObs Y c))) (pw M r)
            (pairT r (pairT M mgfPar))) := by
      let Pm : Fm PTm (n + 1) :=
        le (Syn.shift markovFactor * ap2 (sumF (upwardTailBody w Y)) (var 0) (Syn.shift tailPar))
          (ap2 (sumF (nonidWeightedProdBody (liftParam3 w) (coordMgfObs Y c))) (var 0)
            (Syn.shift (pairT r (pairT M mgfPar))))
      have mmain : Δ ⊢[PRAAx] Pm.subst (Syn.inst (pw M r)) := by
        refine qfIndUpTo (pw M r) (le_QF _ _) ?_ ?_
        · simp only [Pm, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var,
            Syn.inst_zero, Syn.subst_inst_shift]
          ipra_rw [sum_zero (upwardTailBody w Y) tailPar,
            sum_zero (nonidWeightedProdBody (liftParam3 w) (coordMgfObs Y c)) (pairT r (pairT M mgfPar))]
          ipra_le 0
        · simp only [Pm, subst_le, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, subst_ap2,
            Syn.subst_var, Syn.repl_zero, subst_repl_shift]
          refine .impI ?_
          let t := (var 0 : PTm (n + 1))
          let Δt : List (Fm PTm (n + 1)) := lt t (Syn.shift (pw M r)) :: Pm :: Δ.map Fm.shift
          change Δt ⊢[PRAAx] _
          have ih : Δt ⊢[PRAAx] Pm := Prf.hyp1
          have hM1' : Δt ⊢[PRAAx] le one (Syn.shift M) := by
            have hs := hM1.shift
            simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
            exact (hs.wk.wk : Δt ⊢[PRAAx] _)
          have hY' : Δt ⊢[PRAAx] _ := (shift_bound_all2 (Γ := Δ) Y c r M x hY).wk.wk
          have hout := nonid_outcome_mgf_factor (Γ := Δt) Y c (Syn.shift r) t (Syn.shift M)
            (Syn.shift BS) (Syn.shift qS) (Syn.shift R) (Syn.shift x) hM1' hY'
          -- Pointwise comparison at outcome `t`:
          have hle' : Δt ⊢[PRAAx] le (Syn.shift thresh) (Syn.shift R * ap2 (sumF c) (Syn.shift r) (Syn.shift x)) := by
            have hs := hle.shift
            simp only [Fm.shift, subst_le] at hs
            have h1 : Δt ⊢[PRAAx] le (Syn.shift thresh) (Syn.shift (R * C)) := hs.wk.wk
            have hRC_s : Syn.shift (R * C) = Syn.shift R * ap2 (sumF c) (Syn.shift r) (Syn.shift x) := by
              simp [C, Syn.shift]
            rw [hRC_s] at h1
            exact h1
          have hpt : Δt ⊢[PRAAx]
              le (Syn.shift markovFactor * inst2 (upwardTailBody w Y) t (Syn.shift tailPar))
                (inst2 (nonidWeightedProdBody (liftParam3 w) (coordMgfObs Y c)) t
                  (Syn.shift (pairT r (pairT M mgfPar)))) := by
            -- Note `nonidWeight (liftParam3 w) = nonidWeight w`:
            have hW_eq : Δt ⊢[PRAAx]
                nonidWeight (liftParam3 w) (Syn.shift r) t (Syn.shift M) (Syn.shift mgfPar) ≐
                nonidWeight w (Syn.shift r) t (Syn.shift M) (Syn.shift x) := by
              unfold nonidWeight
              refine prod_congr_bounded _ _ _ _ (Syn.shift r) (.allI (.impI ?_))
              let Δj : List (Fm PTm (n + 1 + 1)) := lt (var 0) (Syn.shift (Syn.shift r)) :: Δt.map Fm.shift
              change Δj ⊢[PRAAx] _
              simp only [shift_pairT]
              have hmp_s2 : Syn.shift (Syn.shift mgfPar) =
                  pairT (pairT (Syn.shift (Syn.shift BS)) (Syn.shift (Syn.shift qS)))
                    (pairT (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift x))) := by
                simp [mgfPar, Syn.shift]
              refine (nonidDigitBody_at (liftParam3 w) (var 0) (Syn.shift t) (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift mgfPar))).eqTrans ?_
              rw [hmp_s2]
              refine (liftParam3_at w (var 0) (dg (Syn.shift (Syn.shift M)) (var 0) (Syn.shift t)) _ _ (Syn.shift (Syn.shift x))).eqTrans ?_
              exact (nonidDigitBody_at w (var 0) (Syn.shift t) (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift x))).eqSymm
            have htp_s : Syn.shift tailPar =
                pairT (pairT (Syn.shift thresh) (Syn.shift R))
                  (pairT (Syn.shift r) (pairT (Syn.shift M) (Syn.shift x))) := by
              simp [tailPar, thresh, Syn.shift]
            have eL_at : Δt ⊢[PRAAx] inst2 (upwardTailBody w Y) t (Syn.shift tailPar) ≐
                nonidWeight w (Syn.shift r) t (Syn.shift M) (Syn.shift x) *
                  leInd (Syn.shift thresh) (Syn.shift R * nonidSumObs Y (Syn.shift r) t (Syn.shift M) (Syn.shift x)) := by
              rw [htp_s]
              exact upwardTailBody_at w Y t (Syn.shift thresh) (Syn.shift R) (Syn.shift r) (Syn.shift M) (Syn.shift x)
            have eR_at : Δt ⊢[PRAAx]
                inst2 (nonidWeightedProdBody (liftParam3 w) (coordMgfObs Y c)) t
                  (Syn.shift (pairT r (pairT M mgfPar))) ≐
                nonidWeight w (Syn.shift r) t (Syn.shift M) (Syn.shift x) *
                  (pw (Syn.shift BS) (Syn.shift R * nonidSumObs Y (Syn.shift r) t (Syn.shift M) (Syn.shift x)) *
                    pw (Syn.shift qS)
                      (monus (Syn.shift R * ap2 (sumF c) (Syn.shift r) (Syn.shift x))
                        (Syn.shift R * nonidSumObs Y (Syn.shift r) t (Syn.shift M) (Syn.shift x)))) := by
              have h1 : Δt ⊢[PRAAx]
                  inst2 (nonidWeightedProdBody (liftParam3 w) (coordMgfObs Y c)) t
                    (Syn.shift (pairT r (pairT M mgfPar))) ≐
                  nonidWeight (liftParam3 w) (Syn.shift r) t (Syn.shift M) (Syn.shift mgfPar) *
                    nonidProdObs (coordMgfObs Y c) (Syn.shift r) t (Syn.shift M) (Syn.shift mgfPar) := by
                simp only [shift_pairT]
                exact nonidWeightedProdBody_at (liftParam3 w) (coordMgfObs Y c) t (Syn.shift r) (Syn.shift M) (Syn.shift mgfPar)
              have hmgf_s : Syn.shift mgfPar =
                  pairT (pairT (Syn.shift BS) (Syn.shift qS)) (pairT (Syn.shift R) (Syn.shift x)) := by
                simp [mgfPar, Syn.shift]
              have hout2 : Δt ⊢[PRAAx]
                  nonidProdObs (coordMgfObs Y c) (Syn.shift r) t (Syn.shift M) (Syn.shift mgfPar) ≐
                  pw (Syn.shift BS) (Syn.shift R * nonidSumObs Y (Syn.shift r) t (Syn.shift M) (Syn.shift x)) *
                    pw (Syn.shift qS)
                      (monus (Syn.shift R * ap2 (sumF c) (Syn.shift r) (Syn.shift x))
                        (Syn.shift R * nonidSumObs Y (Syn.shift r) t (Syn.shift M) (Syn.shift x))) := by
                rw [hmgf_s]; exact hout.andE₂
              exact h1.eqTrans (congrMul hW_eq hout2)
            let RS := Syn.shift R * nonidSumObs Y (Syn.shift r) t (Syn.shift M) (Syn.shift x)
            let RC := Syn.shift R * ap2 (sumF c) (Syn.shift r) (Syn.shift x)
            have hRS_RC0 : Δt ⊢[PRAAx] le RS RC := mul_le_mul_left (Syn.shift R) hout.andE₁
            ipra_cases (lt_or_le RS (Syn.shift thresh)) as [hmiss, hhit] with
              [eL_at, eR_at, hRS_RC0, hle']
            · let Δm := lt RS (Syn.shift thresh) :: Δt
              change Δm ⊢[PRAAx] _
              have hind0 : Δm ⊢[PRAAx] leInd (Syn.shift thresh) RS ≐ zero :=
                leInd_of_gt hmiss
              have hL0 : Δm ⊢[PRAAx]
                  Syn.shift markovFactor * inst2 (upwardTailBody w Y) t (Syn.shift tailPar) ≐ zero := by
                ipra_lc 𝔞 (Syn.shift markovFactor) *
                  (natEq eL_at +
                    𝔞 (nonidWeight w (Syn.shift r) t (Syn.shift M) (Syn.shift x)) * natEq hind0)
              exact le_congr hL0.eqSymm (.eqRefl _) (zero_le _)
            · let Δh := le (Syn.shift thresh) RS :: Δt
              change Δh ⊢[PRAAx] _
              have hind1 : Δh ⊢[PRAAx] leInd (Syn.shift thresh) RS ≐ one := leInd_of_le hhit
              let d := monus RS (Syn.shift thresh)
              let u := monus RC RS
              have ed1 : Δh ⊢[PRAAx] RS ≐ Syn.shift thresh + d := eq_add_of_le hhit
              have ed2 : Δh ⊢[PRAAx] RC ≐ RS + u := eq_add_of_le hRS_RC0
              have ed3 : Δh ⊢[PRAAx] RC ≐ Syn.shift thresh + monus RC (Syn.shift thresh) :=
                eq_add_of_le hle'
              have emon_split : Δh ⊢[PRAAx] monus RC (Syn.shift thresh) ≐ d + u := by
                have hadd : Δh ⊢[PRAAx] Syn.shift thresh + monus RC (Syn.shift thresh) ≐ Syn.shift thresh + (d + u) := by
                  ipra_lc -natEq ed3 + natEq ed2 + natEq ed1
                exact add_left_cancel hadd
              have hmf_s : Syn.shift markovFactor =
                  pw (Syn.shift BS) (Syn.shift thresh) * pw (Syn.shift qS) (monus RC (Syn.shift thresh)) := by
                simp [markovFactor, RC, C, Syn.shift]
              have hpow_step : Δh ⊢[PRAAx] le (pw (Syn.shift qS) d) (pw (Syn.shift BS) d) :=
                pw_le_pw d (by
                  have hBS_s : Syn.shift BS = Syn.shift qS + Syn.shift p := by simp [BS, Syn.shift]
                  rw [hBS_s]; exact le_add_right (Syn.shift qS) (Syn.shift p))
              have eqS_split : Δh ⊢[PRAAx] pw (Syn.shift qS) (monus RC (Syn.shift thresh)) ≐
                  pw (Syn.shift qS) d * pw (Syn.shift qS) u :=
                (congrAp2 powF emon_split (.eqRefl _)).eqTrans (pw_add _ _ _)
              have eBS_split : Δh ⊢[PRAAx] pw (Syn.shift BS) RS ≐
                  pw (Syn.shift BS) (Syn.shift thresh) * pw (Syn.shift BS) d :=
                (congrAp2 powF ed1 (.eqRefl _)).eqTrans (pw_add _ _ _)
              rw [hmf_s]
              ipra_le (𝔞 (nonidWeight w (Syn.shift r) t (Syn.shift M) (Syn.shift x)) *
                𝔞 (pw (Syn.shift BS) (Syn.shift thresh)) * 𝔞 (pw (Syn.shift qS) u)) * sl hpow_step with
                (𝔞 (pw (Syn.shift BS) (Syn.shift thresh)) * 𝔞 (pw (Syn.shift qS) (monus RC (Syn.shift thresh)))) *
                  (natEq eL_at +
                    𝔞 (nonidWeight w (Syn.shift r) t (Syn.shift M) (Syn.shift x)) * natEq hind1) +
                (𝔞 (nonidWeight w (Syn.shift r) t (Syn.shift M) (Syn.shift x)) *
                  𝔞 (pw (Syn.shift BS) (Syn.shift thresh))) * natEq eqS_split -
                natEq eR_at -
                (𝔞 (nonidWeight w (Syn.shift r) t (Syn.shift M) (Syn.shift x)) * 𝔞 (pw (Syn.shift qS) u)) *
                  natEq eBS_split
          have esL := sum_succ' (Γ := Δt) (upwardTailBody w Y) t (Syn.shift tailPar)
          have esR := sum_succ' (Γ := Δt) (nonidWeightedProdBody (liftParam3 w) (coordMgfObs Y c)) t
            (Syn.shift (pairT r (pairT M mgfPar)))
          ipra_le sl ih + sl hpt with
            𝔞 (Syn.shift markovFactor) * natEq esL - natEq esR
      simp only [Pm, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] at mmain
      exact mmain
    -- Combine `hmarkov`, `hmgf_prod`, and `hexp2`, then cancel `pw BS Msum * pw qS (R * C) * pw qS E`:
    have eBS_th : Δ ⊢[PRAAx] pw BS thresh ≐ pw BS Msum * pw BS E := pw_add BS Msum E
    have eqS_RC : Δ ⊢[PRAAx] pw qS (monus (R * C) thresh) * pw qS Msum * pw qS E ≐ pw qS (R * C) := by
      have em : Δ ⊢[PRAAx] monus (R * C) thresh + Msum + E ≐ R * C := by
        have e0 : Δ ⊢[PRAAx] R * C ≐ thresh + monus (R * C) thresh := eq_add_of_le hle
        ipra_lc [thresh] -natEq e0
      have e1 : Δ ⊢[PRAAx] pw qS (monus (R * C) thresh) * pw qS Msum ≐ pw qS (monus (R * C) thresh + Msum) :=
        (pw_add qS _ _).eqSymm
      have e2 : Δ ⊢[PRAAx] pw qS (monus (R * C) thresh + Msum) * pw qS E ≐ pw qS (monus (R * C) thresh + Msum + E) :=
        (pw_add qS _ _).eqSymm
      exact (congrMul e1 (.eqRefl _)).eqTrans (e2.eqTrans (congrAp2 powF em (.eqRefl qS)))
    let cancelFac := pw BS Msum * pw qS (R * C) * pw qS E
    have hcancel_pos : Δ ⊢[PRAAx] le one cancelFac :=
      Common.one_le_mul _ _
        (Common.one_le_mul _ _ (pw_one_le hBS1 Msum) (pw_one_le hqS1 (R * C)))
        (pw_one_le hqS1 E)
    let TailSum := ap2 (sumF (upwardTailBody w Y)) (pw M r) tailPar
    have hmgf_prod' : Δ ⊢[PRAAx]
        le (ap2 (sumF (nonidWeightedProdBody (liftParam3 w) (coordMgfObs Y c))) (pw M r)
              (pairT r (pairT M mgfPar)) * pw qS Msum)
           (nonidTotalMass w r M x * pw qS (R * C) * pw BS Msum) := hmgf_prod
    have hexp2' : Δ ⊢[PRAAx] le (pw two K * pw qS E) (pw BS E) := hexp2
    have hbig : Δ ⊢[PRAAx] le (cancelFac * (pw two K * TailSum))
        (cancelFac * nonidTotalMass w r M x) := by
      dsimp only [markovFactor] at hmarkov
      dsimp only [cancelFac]
      ipra_le (𝔞 (pw BS Msum) * 𝔞 (pw qS (R * C)) * 𝔞 TailSum) * sl hexp2' +
        (𝔞 (pw qS Msum) * 𝔞 (pw qS E)) * sl hmarkov +
        𝔞 (pw qS E) * sl hmgf_prod' with
        (𝔞 (pw BS Msum) * 𝔞 (pw BS E) * 𝔞 TailSum) * natEq eqS_RC +
        (𝔞 (pw qS (monus (R * C) thresh)) * 𝔞 (pw qS Msum) * 𝔞 (pw qS E) * 𝔞 TailSum) * natEq eBS_th
    exact Common.mul_cancel_le hcancel_pos hbig

private theorem add_monus_add_left (a b c : PTm n) :
    Γ ⊢[PRAAx] monus (a + b) (a + c) ≐ monus b c := by
  refine .orE (le_total b c) ?_ ?_
  · have hbc : (le b c :: Γ) ⊢[PRAAx] le b c := Prf.hyp0
    have habc : (le b c :: Γ) ⊢[PRAAx] monus (a + b) (a + c) ≐ zero :=
      Common.add_le_add (le_refl a) hbc
    exact habc.eqTrans hbc.eqSymm
  · have hcb : (le c b :: Γ) ⊢[PRAAx] le c b := Prf.hyp0
    have heb : (le c b :: Γ) ⊢[PRAAx] a + b ≐ (a + c) + monus b c := by
      have e0 := eq_add_of_le hcb
      ipra_lc natEq e0
    exact (congrMonus heb (.eqRefl _)).eqTrans (add_monus' (monus b c) (a + c))

/-- Flipped observable `Y(j, a, x) = c(j, x) ∸ X(j, a, x)` for downward tail concentration. -/
def flipObs (X : PTm 3) (c : PTm 2) : PTm 3 :=
  monus (Syn.subst ![var 0, var 2] c) X

theorem flipObs_at (X : PTm 3) (c : PTm 2) (j a x : PTm n) :
    inst3 (flipObs X c) j a x = monus (inst2 c j x) (inst3 X j a x) := by
  have hc : Syn.subst ![j, a, x] (Syn.subst ![var 0, var 2] c) = inst2 c j x := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  simp only [flipObs, inst3, PTm.subst_monus, hc]

/-- Outcome-level downward tail indicator weighted by `P_r(t)`:
`P_r(t) · [R · ∑_{j < r} X(j, dg_j t, x) + drop ≤ R · ∑_{j < r} c(j, x)]`,
over `0 = t`, `1 = ⟨⟨drop, R⟩, ⟨r, ⟨M, x⟩⟩⟩`. -/
def downwardTailBody (w X : PTm 3) (c : PTm 2) : PTm 2 :=
  let dr := fstT (var 1)
  let rmx := sndT (var 1)
  let drop := fstT dr
  let R := sndT dr
  let r := fstT rmx
  let mx := sndT rmx
  let x := sndT mx
  ap2 (prodF (nonidDigitBody w)) r (pairT (var 0) mx) *
    leInd (R * ap2 (sumF (nonidDigitBody X)) r (pairT (var 0) mx) + drop)
      (R * ap2 (sumF c) r x)

theorem downwardTailBody_at (w X : PTm 3) (c : PTm 2) (t drop R r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (downwardTailBody w X c) t (pairT (pairT drop R) (pairT r (pairT M x))) ≐
      nonidWeight w r t M x * leInd (R * nonidSumObs X r t M x + drop) (R * ap2 (sumF c) r x) := by
  let par := pairT (pairT drop R) (pairT r (pairT M x))
  have hrw : inst2 (downwardTailBody w X c) t par =
      ap2 (prodF (nonidDigitBody w)) (fstT (sndT par)) (pairT t (sndT (sndT par))) *
      leInd (sndT (fstT par) * ap2 (sumF (nonidDigitBody X)) (fstT (sndT par)) (pairT t (sndT (sndT par))) +
          fstT (fstT par))
        (sndT (fstT par) * ap2 (sumF c) (fstT (sndT par)) (sndT (sndT (sndT par)))) := by
    simp [downwardTailBody, leInd, sg, inst2]
  rw [hrw]
  have edr : Γ ⊢[PRAAx] fstT (fstT par) ≐ drop := (fst_pair _ _).fstE
  have eR : Γ ⊢[PRAAx] sndT (fstT par) ≐ R := (fst_pair _ _).sndE
  have er : Γ ⊢[PRAAx] fstT (sndT par) ≐ r := (snd_pair _ _).fstE
  have emx : Γ ⊢[PRAAx] sndT (sndT par) ≐ pairT M x := (snd_pair _ _).sndE
  have ex : Γ ⊢[PRAAx] sndT (sndT (sndT par)) ≐ x := (snd_pair _ _).sndE.sndE
  have eW : Γ ⊢[PRAAx] ap2 (prodF (nonidDigitBody w)) (fstT (sndT par)) (pairT t (sndT (sndT par))) ≐
      nonidWeight w r t M x :=
    congrAp2 (prodF (nonidDigitBody w)) er (congrPairT (.eqRefl t) emx)
  have eS : Γ ⊢[PRAAx] ap2 (sumF (nonidDigitBody X)) (fstT (sndT par)) (pairT t (sndT (sndT par))) ≐
      nonidSumObs X r t M x :=
    congrAp2 (sumF (nonidDigitBody X)) er (congrPairT (.eqRefl t) emx)
  have eC : Γ ⊢[PRAAx] ap2 (sumF c) (fstT (sndT par)) (sndT (sndT (sndT par))) ≐ ap2 (sumF c) r x :=
    congrAp2 (sumF c) er ex
  exact congrMul eW
    (congrMonus (.eqRefl one)
      (Common.congrSg (congrMonus (congrAdd (congrMul eR eS) edr) (congrMul eR eC))))

/-- **`exp`-Free `2^{-K}` Downward Exponential Bernstein–Hoeffding Concentration**:
for non-identically distributed independent `0 ≤ X(j, a) ≤ c(j)` (`j < r, a < M`), flipping
`Y(j, a) = c(j) ∸ X(j, a)` proves that at `drop = M_flip + E` with `K · (⌊q^* / p⌋ + 1) ≤ E`:
`2^K · ∑_{t < M^r} P_r(t) · [R · ∑_{j < r} X(j, dg_j t) + drop ≤ R · ∑_{j < r} c(j)] ≤ ∏_{j < r} W_j`. -/
theorem downward_exponential_concentration (w X : PTm 3) (c : PTm 2)
    (r M p q L₀ K E x : PTm n)
    (hM1 : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hL₀ : Γ ⊢[PRAAx] le one L₀)
    (hWj : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      le one (ap2 (sumF (coordOutcomeBody w)) (Syn.shift M) (pairT (var 0) (Syn.shift x)))))
    (hpc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      le (Syn.shift p * inst2 c (var 0) (Syn.shift x)) (Syn.shift q)))
    (hX : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
        le (inst3 X (var 1) (var 0) (Syn.shift (Syn.shift x)))
          (inst2 c (var 1) (Syn.shift (Syn.shift x))))))
    (hKE : Γ ⊢[PRAAx] le (K * (quo (q * (q * L₀)) p + one)) E) :
    let Y := flipObs X c
    let R := q * L₀
    let mbPar := pairT (pairT p q) (pairT L₀ (pairT M x))
    let Mflip := ap2 (sumF (coordMeanProxyBody w Y c)) r mbPar
    let downPar := pairT (pairT (Mflip + E) R) (pairT r (pairT M x))
    Γ ⊢[PRAAx] le (pw two K * ap2 (sumF (downwardTailBody w X c)) (pw M r) downPar)
      (nonidTotalMass w r M x) := by
  intro Y R mbPar Mflip downPar
  have hY : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
        le (inst3 Y (var 1) (var 0) (Syn.shift (Syn.shift x)))
          (inst2 c (var 1) (Syn.shift (Syn.shift x))))) := by
    refine .allI (.impI (.allI (.impI ?_)))
    rw [flipObs_at]
    exact Common.monus_le_self _ _
  have hup := upward_exponential_concentration w Y c r M p q L₀ K E x hM1 hp hq hL₀ hWj hpc hY hKE
  -- Show `downwardTailBody` equals `upwardTailBody` on every outcome `t < M^r`:
  have heq_sums : Γ ⊢[PRAAx]
      ap2 (sumF (downwardTailBody w X c)) (pw M r) downPar ≐
      ap2 (sumF (upwardTailBody w Y)) (pw M r) downPar := by
    refine sum_congr_bounded _ _ _ _ (pw M r) (.allI (.impI ?_))
    let t := (var 0 : PTm (n + 1))
    let Δt : List (Fm PTm (n + 1)) := lt t (Syn.shift (pw M r)) :: Γ.map Fm.shift
    change Δt ⊢[PRAAx] _
    have hM1' : Δt ⊢[PRAAx] le one (Syn.shift M) := by
      have hs := hM1.shift
      simp only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
      exact (hs.wk : Δt ⊢[PRAAx] _)
    have hM' : Δt ⊢[PRAAx] Syn.shift M ≐ succ (pred (Syn.shift M)) := Common.pos_of_one_le hM1'
    have hX' := (shift_bound_all2 (Γ := Γ) X c r M x hX).wk (ψ := lt t (Syn.shift (pw M r)))
    -- Prove `nonidSumObs X + nonidSumObs Y ≐ ap2 (sumF c)` at outcome `t` by `qfIndUpTo (Syn.shift r)`:
    have hcomp_sum : Δt ⊢[PRAAx]
        nonidSumObs X (Syn.shift r) t (Syn.shift M) (Syn.shift x) +
          nonidSumObs Y (Syn.shift r) t (Syn.shift M) (Syn.shift x) ≐
        ap2 (sumF c) (Syn.shift r) (Syn.shift x) := by
      let Ps : Fm PTm (n + 1 + 1) :=
        ap2 (sumF (nonidDigitBody X)) (var 0) (Syn.shift (pairT t (pairT (Syn.shift M) (Syn.shift x)))) +
          ap2 (sumF (nonidDigitBody Y)) (var 0) (Syn.shift (pairT t (pairT (Syn.shift M) (Syn.shift x)))) ≐
        ap2 (sumF c) (var 0) (Syn.shift (Syn.shift x))
      have ms : Δt ⊢[PRAAx] Ps.subst (Syn.inst (Syn.shift r)) := by
        refine qfIndUpTo (Syn.shift r) trivial ?_ ?_
        · simp only [Ps, Fm.subst_eq, PTm.subst_add, subst_ap2, Syn.subst_var,
            Syn.inst_zero, Syn.subst_inst_shift]
          ipra_rw [sum_zero (nonidDigitBody X) _, sum_zero (nonidDigitBody Y) _, sum_zero c _]
          ipra_ring
        · simp only [Ps, Fm.subst_eq, PTm.subst_add, ConciseIPRA.PTm.subst_succ, subst_ap2,
            Syn.subst_var, Syn.repl_zero, subst_repl_shift]
          refine .impI ?_
          let j := (var 0 : PTm (n + 1 + 1))
          let Δj : List (Fm PTm (n + 1 + 1)) := lt j (Syn.shift (Syn.shift r)) :: Ps :: Δt.map Fm.shift
          change Δj ⊢[PRAAx] _
          have hj : Δj ⊢[PRAAx] lt j (Syn.shift (Syn.shift r)) := Prf.hyp0
          have ih : Δj ⊢[PRAAx] Ps := Prf.hyp1
          have hM'' : Δj ⊢[PRAAx] Syn.shift (Syn.shift M) ≐ succ (pred (Syn.shift (Syn.shift M))) := by
            have hs := hM'.shift
            simp only [Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_succ, PTm.subst_pred] at hs
            exact (hs.wk.wk : Δj ⊢[PRAAx] _)
          have hdg_lt : Δj ⊢[PRAAx] lt (dg (Syn.shift (Syn.shift M)) j (Syn.shift t)) (Syn.shift (Syn.shift M)) :=
            ProductPower.rem_lt'' hM'' _
          have hX_j := (hX'.allOpen.wk.wk : Δj ⊢[PRAAx] _).impE hj
          have hX_at : Δj ⊢[PRAAx]
              le (inst3 X j (dg (Syn.shift (Syn.shift M)) j (Syn.shift t)) (Syn.shift (Syn.shift x)))
                (inst2 c j (Syn.shift (Syn.shift x))) := by
            have h1 := Prf.allE (dg (Syn.shift (Syn.shift M)) j (Syn.shift t)) hX_j
            simp only [Fm.subst_imp, subst_lt, subst_le, Syn.subst_var, Syn.inst_zero,
              Syn.subst_inst_shift] at h1
            have hrwX : Syn.subst (Syn.inst (dg (Syn.shift (Syn.shift M)) j (Syn.shift t)))
                (inst3 X (var 1) (var 0) (Syn.shift (Syn.shift (Syn.shift x)))) =
                inst3 X j (dg (Syn.shift (Syn.shift M)) j (Syn.shift t)) (Syn.shift (Syn.shift x)) := by
              simp only [inst3, Syn.subst_subst]
              congr 1; funext k; fin_cases k <;> simp [j, Syn.inst_zero, Syn.subst_inst_shift]
            have hrwc : Syn.subst (Syn.inst (dg (Syn.shift (Syn.shift M)) j (Syn.shift t)))
                (inst2 c (var 1) (Syn.shift (Syn.shift (Syn.shift x)))) =
                inst2 c j (Syn.shift (Syn.shift x)) := by
              simp only [inst2, Syn.subst_subst]
              congr 1; funext k; fin_cases k <;> simp [j, Syn.inst_zero, Syn.subst_inst_shift]
            rw [hrwX, hrwc] at h1
            exact h1.impE hdg_lt
          have e1 := sum_succ' (Γ := Δj) (nonidDigitBody X) j (Syn.shift (pairT t (pairT (Syn.shift M) (Syn.shift x))))
          have e2 := sum_succ' (Γ := Δj) (nonidDigitBody Y) j (Syn.shift (pairT t (pairT (Syn.shift M) (Syn.shift x))))
          have e3 := sum_succ' (Γ := Δj) c j (Syn.shift (Syn.shift x))
          have edX : Δj ⊢[PRAAx]
              inst2 (nonidDigitBody X) j (Syn.shift (pairT t (pairT (Syn.shift M) (Syn.shift x)))) ≐
              inst3 X j (dg (Syn.shift (Syn.shift M)) j (Syn.shift t)) (Syn.shift (Syn.shift x)) := by
            simp only [shift_pairT]; exact nonidDigitBody_at X j _ _ _
          have edY : Δj ⊢[PRAAx]
              inst2 (nonidDigitBody Y) j (Syn.shift (pairT t (pairT (Syn.shift M) (Syn.shift x)))) ≐
              monus (inst2 c j (Syn.shift (Syn.shift x)))
                (inst3 X j (dg (Syn.shift (Syn.shift M)) j (Syn.shift t)) (Syn.shift (Syn.shift x))) := by
            simp only [shift_pairT]
            have h0 := nonidDigitBody_at (Γ := Δj) Y j (Syn.shift t) (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift x))
            rw [flipObs_at] at h0
            exact h0
          have emon := eq_add_of_le hX_at
          ipra_lc natEq e1 + natEq e2 + natEq ih + natEq edX + natEq edY - natEq emon - natEq e3
      simp only [Ps, Fm.subst_eq, PTm.subst_add, subst_ap2, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] at ms
      exact ms
    -- From `SX + SY = C`, `(R * SX + drop) ∸ (R * C) = drop ∸ (R * SY)`:
    have hmon_eq : Δt ⊢[PRAAx]
        monus (Syn.shift R * nonidSumObs X (Syn.shift r) t (Syn.shift M) (Syn.shift x) + Syn.shift (Mflip + E))
          (Syn.shift R * ap2 (sumF c) (Syn.shift r) (Syn.shift x)) ≐
        monus (Syn.shift (Mflip + E))
          (Syn.shift R * nonidSumObs Y (Syn.shift r) t (Syn.shift M) (Syn.shift x)) := by
      have hRC_split : Δt ⊢[PRAAx]
          Syn.shift R * ap2 (sumF c) (Syn.shift r) (Syn.shift x) ≐
          Syn.shift R * nonidSumObs X (Syn.shift r) t (Syn.shift M) (Syn.shift x) +
            Syn.shift R * nonidSumObs Y (Syn.shift r) t (Syn.shift M) (Syn.shift x) :=
        (congrMul (.eqRefl _) hcomp_sum.eqSymm).eqTrans (mul_add _ _ _)
      exact (congrMonus (.eqRefl _) hRC_split).eqTrans (add_monus_add_left _ _ _)
    have hdp_s : Syn.shift downPar =
        pairT (pairT (Syn.shift (Mflip + E)) (Syn.shift R))
          (pairT (Syn.shift r) (pairT (Syn.shift M) (Syn.shift x))) := by
      simp [downPar, Syn.shift]
    rw [hdp_s]
    have eD := downwardTailBody_at (Γ := Δt) w X c t (Syn.shift (Mflip + E)) (Syn.shift R) (Syn.shift r) (Syn.shift M) (Syn.shift x)
    have eU := upwardTailBody_at (Γ := Δt) w Y t (Syn.shift (Mflip + E)) (Syn.shift R) (Syn.shift r) (Syn.shift M) (Syn.shift x)
    exact eD.eqTrans
      ((congrMul (.eqRefl _) (congrMonus (.eqRefl one) (Common.congrSg hmon_eq))).eqTrans eU.eqSymm)
  exact le_congr (congrMul (.eqRefl _) heq_sums).eqSymm (.eqRefl _) hup

end ExponentialBernsteinHoeffding

/-! ## Section 4: Grouped Fluctuation Bound and Simultaneous Dilation-Net Witness Extractor -/

section GroupedDeviationAndNetSelection

/-- Strict-less-than indicator `[a < b] = sg(b ∸ a)`. -/
def ltInd (a b : PTm n) : PTm n :=
  sg (monus b a)

theorem ltInd_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] ltInd a b ≐ one := by
  have hm : Γ ⊢[PRAAx] monus b a ≐ succ (pred (monus b a)) :=
    Common.pos_of_one_le (Common.one_le_monus_of_lt a b h)
  exact (Common.congrSg hm).eqTrans (sg_succ _)

theorem ltInd_of_ge {a b : PTm n} (h : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] ltInd a b ≐ zero :=
  (Common.congrSg h).eqTrans sg_zero

/-- Pointwise grouped downward-deviation cover:
if `∑_{g < G} S(g, x) < ∑_{g < G} T(g, x)`, then at least one group `g < G` has `S(g, x) < T(g, x)`,
i.e. `[∑_{g < G} S(g) < ∑_{g < G} T(g)] ≤ sg (∑_{g < G} [S(g) < T(g)])`. -/
theorem grouped_downward_cover (S T : PTm 2) (G x : PTm n) :
    let diffBody : PTm 2 := sg (monus T S)
    Γ ⊢[PRAAx] le (ltInd (ap2 (sumF S) G x) (ap2 (sumF T) G x))
      (sg (ap2 (sumF diffBody) G x)) := by
  intro diffBody
  ipra_cases (lt_or_le (ap2 (sumF S) G x) (ap2 (sumF T) G x)) as [hbad, hok]
  · -- Suppose by contradiction `ap2 (sumF diffBody) G x = 0`; then `T(g) ≤ S(g)` for all `g < G`:
    let Δ : List (Fm PTm n) := lt (ap2 (sumF S) G x) (ap2 (sumF T) G x) :: Γ
    ipra_cases (zero_or_succ (ap2 (sumF diffBody) G x)) as [hz, hpos] with [hbad]
    · let Δ0 : List (Fm PTm n) := (ap2 (sumF diffBody) G x ≐ zero) :: Δ
      change Δ0 ⊢[PRAAx] _
      have hall_ge : Δ0 ⊢[PRAAx] le (ap2 (sumF T) G x) (ap2 (sumF S) G x) := by
        refine sum_le_params T S x x G (.allI (.impI ?_))
        let g := (var 0 : PTm (n + 1))
        let Δg : List (Fm PTm (n + 1)) := lt g (Syn.shift G) :: Δ0.map Fm.shift
        change Δg ⊢[PRAAx] _
        have hz' : Δg ⊢[PRAAx] ap2 (sumF diffBody) (Syn.shift G) (Syn.shift x) ≐ zero := by
          have hs := hz.shift
          simp only [Fm.shift, Fm.subst_eq, subst_ap2, ConciseIPRA.PTm.subst_zero] at hs
          exact (hs.wk : Δg ⊢[PRAAx] _)
        have hterm0 : Δg ⊢[PRAAx] inst2 diffBody g (Syn.shift x) ≐ zero :=
          sum_zero_elim diffBody hz' Prf.hyp0
        have hrw : inst2 diffBody g (Syn.shift x) =
            sg (monus (inst2 T g (Syn.shift x)) (inst2 S g (Syn.shift x))) := by
          simp [diffBody, sg, inst2]
        rw [hrw] at hterm0
        ipra_cases (lt_or_le (inst2 S g (Syn.shift x)) (inst2 T g (Syn.shift x))) as [hlt_g, hge_g] with [hterm0]
        · have h1 := ltInd_of_lt hlt_g
          unfold ltInd at h1
          exact .botE _ (succ_ne_zero (h1.eqSymm.eqTrans hterm0))
        · exact hge_g
      exact .botE _ (le_lt_absurd _ hall_ge hbad)
    · have eL := ltInd_of_lt hbad
      have eR := (Common.congrSg hpos).eqTrans (sg_succ _)
      exact le_congr eL.eqSymm eR.eqSymm (le_refl one)
  · have eL := ltInd_of_ge hok
    exact le_congr eL.eqSymm (.eqRefl _) (zero_le _)

/-- **Grouped Downward Fluctuation Bound (`openai_erh_main.tex` lines 2067–2075)**:
on a finite weighted probability space `(ω < Ω, P(ω, x))` of total weight `W_tot = ∑_{ω < Ω} P(ω, x)`,
given `G` group observables `S(ω, g, x)` and thresholds `T(g, x)` (represented via group failure
indicators `A(ω, g, x)` with `A_tot(ω) ≤ sg (∑_{g < G} A(ω, g, x))`), if every group `g < G` has
`2^K · ∑_{ω < Ω} P(ω, x) A(ω, g, x) ≤ W_tot`, then
`2^K · ∑_{ω < Ω} P(ω, x) sg(∑_{g < G} A(ω, g, x)) ≤ G · W_tot`. -/
theorem grouped_downward_union_concentration (P : PTm 2) (A : PTm 3)
    (Ω G K x : PTm n)
    (hgrp : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift G) ⟶
      le (pw two (Syn.shift K) * inst2 (pB (aw P A)) (var 0) (pairT (Syn.shift Ω) (Syn.shift x)))
        (ap2 (sumF P) (Syn.shift Ω) (Syn.shift x)))) :
    let Wtot := ap2 (sumF P) Ω x
    Γ ⊢[PRAAx] le (pw two K * ap2 (sumF (UB P A)) Ω (pairT G x)) (G * Wtot) := by
  intro Wtot
  have hunion : Γ ⊢[PRAAx] le (ap2 (sumF (UB P A)) Ω (pairT G x))
      (ap2 (sumF (pB (aw P A))) G (pairT Ω x)) :=
    union_bound P A Ω G x
  -- Prove `2^K * ∑_{g < G} pB(aw P A)(g) ≤ G * Wtot` by `qfIndUpTo G`:
  have hsum_bd : Γ ⊢[PRAAx]
      le (pw two K * ap2 (sumF (pB (aw P A))) G (pairT Ω x)) (G * Wtot) := by
    let Q : Fm PTm (n + 1) :=
      le (pw two (Syn.shift K) * ap2 (sumF (pB (aw P A))) (var 0) (pairT (Syn.shift Ω) (Syn.shift x)))
        (var 0 * Syn.shift Wtot)
    have main : Γ ⊢[PRAAx] Q.subst (Syn.inst G) := by
      refine qfIndUpTo G (le_QF _ _) ?_ ?_
      · simp only [Q, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        ipra_rw [sum_zero (pB (aw P A)) (pairT Ω x)]
        ipra_le 0
      · simp only [Q, subst_le, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
          two, one, subst_ap2, subst_pairT, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let g := (var 0 : PTm (n + 1))
        let Δ : List (Fm PTm (n + 1)) := lt g (Syn.shift G) :: Q :: Γ.map Fm.shift
        change Δ ⊢[PRAAx] _
        have ih : Δ ⊢[PRAAx] Q := Prf.hyp1
        have hg : Δ ⊢[PRAAx] le (pw two (Syn.shift K) * inst2 (pB (aw P A)) g (pairT (Syn.shift Ω) (Syn.shift x)))
            (Syn.shift Wtot) := by
          have h0 := (hgrp.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
          have hW_s : Syn.shift Wtot = ap2 (sumF P) (Syn.shift Ω) (Syn.shift x) := by simp [Wtot, Syn.shift]
          rw [hW_s]
          exact h0
        have es := sum_succ' (Γ := Δ) (pB (aw P A)) g (pairT (Syn.shift Ω) (Syn.shift x))
        ipra_le sl ih + sl hg with -𝔞 (pw two (Syn.shift K)) * natEq es
    simp only [Q, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at main
    exact main
  ipra_le 𝔞 (pw two K) * sl hunion + sl hsum_bd

/-- Failure test on outcome `ω` across `N_net` dilation-net points (`0 = ω`, `1 = ⟨N_net, x⟩`):
`netFailTest P bad (ω, ⟨N_net, x⟩) = (1 ∸ P(ω, x)) + ∑_{s < N_net} bad(ω, s, x)`.
Vanishes iff `1 ≤ P(ω, x)` AND `bad(ω, s, x) = 0` for every `s < N_net`. -/
def netFailTest (P : PTm 2) (bad : PTm 3) : PTm 2 :=
  monus one (Syn.subst ![var 0, sndT (var 1)] P) + oB bad

theorem netFailTest_at (P : PTm 2) (bad : PTm 3) (ω Nnet x : PTm n) :
    inst2 (netFailTest P bad) ω (pairT Nnet x) =
      monus one (inst2 P ω (sndT (pairT Nnet x))) + inst2 (oB bad) ω (pairT Nnet x) := by
  have hp : Syn.subst ![ω, pairT Nnet x] (Syn.subst ![var 0, sndT (var 1)] P) =
      inst2 P ω (sndT (pairT Nnet x)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  simp only [netFailTest, inst2, PTm.subst_add, PTm.subst_monus, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, hp]

/-- Explicit primitive-recursive simultaneous dilation-net witness `ω_⋆ < Ω`. -/
def netWitness (P : PTm 2) (bad : PTm 3) (Ω Nnet x : PTm n) : PTm n :=
  Search.mu (netFailTest P bad) Ω (pairT Nnet x)

/-- **Simultaneous Finite Dilation-Net Witness Extractor (`openai_erh_main.tex` lines 2077–2084)**:
given a finite sample space `(ω < Ω, P(ω, x))` with total positive mass `1 ≤ W_tot = ∑_{ω < Ω} P(ω, x)`,
and `N_net` dilation-net points `s < N_net` whose bad indicators `bad(ω, s, x)` satisfy
`2^K · ∑_{ω < Ω} P(ω, x) bad(ω, s, x) ≤ G · W_tot` for all `s < N_net`,
whenever **`G · N_net < 2^K`**, the explicit witness `ω_⋆ = netWitness P bad Ω N_net x` satisfies:
1. `ω_⋆ < Ω`,
2. `1 ≤ P(ω_⋆, x)`, and
3. **`∀ s < N_net, bad(ω_⋆, s, x) ≐ 0`**. -/
theorem simultaneous_net_witness (P : PTm 2) (bad : PTm 3)
    (Ω Nnet G K x : PTm n)
    (hW1 : Γ ⊢[PRAAx] le one (ap2 (sumF P) Ω x))
    (hnet : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift Nnet) ⟶
      le (pw two (Syn.shift K) * inst2 (pB (aw P bad)) (var 0) (pairT (Syn.shift Ω) (Syn.shift x)))
        (Syn.shift G * ap2 (sumF P) (Syn.shift Ω) (Syn.shift x))))
    (hbeat : Γ ⊢[PRAAx] lt (G * Nnet) (pw two K)) :
    let ωs := netWitness P bad Ω Nnet x
    Γ ⊢[PRAAx] lt ωs Ω ⋏ le one (inst2 P ωs x) ⋏
      .all (lt (var 0) (Syn.shift Nnet) ⟶ inst3 bad (Syn.shift ωs) (var 0) (Syn.shift x) ≐ zero) := by
  intro ωs
  let Wtot := ap2 (sumF P) Ω x
  have hspec := Search.search_spec (Γ := Γ) (f := netFailTest P bad) Ω zero (pairT Nnet x)
  -- First prove `ωs < Ω` by ruling out `Ω ≤ ωs`:
  have hlt_Ω : Γ ⊢[PRAAx] lt ωs Ω := by
    ipra_cases (lt_or_le ωs Ω) as [hok, hge] with [hW1, hnet, hbeat]
    · exact hok
    · let Δ : List (Fm PTm n) := le Ω ωs :: Γ
      change Δ ⊢[PRAAx] _
      -- Every `ω < Ω ≤ ωs` has `netFailTest(ω) ≠ 0`, which forces `P(ω) ≤ P(ω) · sg(oB bad(ω))`:
      have hW_le_UB : Δ ⊢[PRAAx] le Wtot (ap2 (sumF (UB P bad)) Ω (pairT Nnet x)) := by
        refine sum_le_params P (UB P bad) x (pairT Nnet x) Ω (.allI (.impI ?_))
        let ω := (var 0 : PTm (n + 1))
        let Δω : List (Fm PTm (n + 1)) := lt ω (Syn.shift Ω) :: Δ.map Fm.shift
        change Δω ⊢[PRAAx] _
        have hge' : Δω ⊢[PRAAx] le (Syn.shift Ω) (Syn.shift ωs) := by
          have hs := hge.shift
          simp only [Fm.shift, subst_le] at hs
          exact (hs.wk : Δω ⊢[PRAAx] _)
        have hω_lt_μ : Δω ⊢[PRAAx] lt ω (Search.mu (netFailTest P bad) (Syn.shift Ω) (pairT (Syn.shift Nnet) (Syn.shift x))) := by
          have h1 : Δω ⊢[PRAAx] lt ω (Syn.shift ωs) := lt_of_lt_of_le Prf.hyp0 hge'
          have hμ_s : Syn.shift ωs =
              Search.mu (netFailTest P bad) (Syn.shift Ω) (pairT (Syn.shift Nnet) (Syn.shift x)) := by
            simp [ωs, netWitness, Search.mu, Syn.shift]
          rw [← hμ_s]; exact h1
        have hne0 : Δω ⊢[PRAAx] neg (inst2 (netFailTest P bad) ω (pairT (Syn.shift Nnet) (Syn.shift x)) ≐ zero) :=
          Search.search_minimal hω_lt_μ
        rw [UnionUtility.inst2_UB]
        simp only [shift_pairT]
        have eP_snd : Δω ⊢[PRAAx] inst2 P ω (sndT (pairT (Syn.shift Nnet) (Syn.shift x))) ≐ inst2 P ω (Syn.shift x) :=
          congrInst2 P (.eqRefl ω) (snd_pair _ _)
        ipra_cases (zero_or_succ (inst2 P ω (Syn.shift x))) as [hP0, hPs] with [hne0, eP_snd]
        · exact le_congr hP0.eqSymm (.eqRefl _) (zero_le _)
        · let Δp : List (Fm PTm (n + 1)) := (inst2 P ω (Syn.shift x) ≐ succ (pred (inst2 P ω (Syn.shift x)))) :: Δω
          change Δp ⊢[PRAAx] _
          have hP1 : Δp ⊢[PRAAx] le one (inst2 P ω (sndT (pairT (Syn.shift Nnet) (Syn.shift x)))) :=
            le_congr (.eqRefl one) eP_snd.eqSymm (Common.one_le_of_pos hPs)
          have hmon0 : Δp ⊢[PRAAx] monus one (inst2 P ω (sndT (pairT (Syn.shift Nnet) (Syn.shift x)))) ≐ zero := hP1
          -- If `oB bad = 0`, `netFailTest = 0 + 0 = 0`, contradicting `hne0`:
          ipra_cases (zero_or_succ (inst2 (oB bad) ω (pairT (Syn.shift Nnet) (Syn.shift x)))) as [hoB0, hoBs]
            with [hne0, eP_snd, hmon0]
          · have hft0 : ((inst2 (oB bad) ω (pairT (Syn.shift Nnet) (Syn.shift x)) ≐ zero) :: Δp) ⊢[PRAAx]
                inst2 (netFailTest P bad) ω (pairT (Syn.shift Nnet) (Syn.shift x)) ≐ zero := by
              rw [netFailTest_at]
              exact (congrAdd hmon0 hoB0).eqTrans (add_zero zero)
            exact .botE _ (hne0.impE hft0)
          · have hsg1 := (Common.congrSg hoBs).eqTrans (sg_succ _)
            ipra_le 0 with natEq eP_snd +
              𝔞 (inst2 P ω (sndT (pairT (Syn.shift Nnet) (Syn.shift x)))) * natEq hsg1
      -- Apply `union_bound` and `hnet`:
      have hunion : Δ ⊢[PRAAx] le (ap2 (sumF (UB P bad)) Ω (pairT Nnet x))
          (ap2 (sumF (pB (aw P bad))) Nnet (pairT Ω x)) :=
        union_bound P bad Ω Nnet x
      have hsum_net : Δ ⊢[PRAAx]
          le (pw two K * ap2 (sumF (pB (aw P bad))) Nnet (pairT Ω x))
            (Nnet * (G * Wtot)) := by
        let Qn : Fm PTm (n + 1) :=
          le (pw two (Syn.shift K) * ap2 (sumF (pB (aw P bad))) (var 0) (pairT (Syn.shift Ω) (Syn.shift x)))
            (var 0 * (Syn.shift G * Syn.shift Wtot))
        have mn : Δ ⊢[PRAAx] Qn.subst (Syn.inst Nnet) := by
          refine qfIndUpTo Nnet (le_QF _ _) ?_ ?_
          · simp only [Qn, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
              Syn.inst_zero, Syn.subst_inst_shift, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
            ipra_rw [sum_zero (pB (aw P bad)) (pairT Ω x)]
            ipra_le 0
          · simp only [Qn, subst_le, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
              two, one, subst_ap2, subst_pairT, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
            refine .impI ?_
            let s := (var 0 : PTm (n + 1))
            let Δs : List (Fm PTm (n + 1)) := lt s (Syn.shift Nnet) :: Qn :: Δ.map Fm.shift
            change Δs ⊢[PRAAx] _
            have ih : Δs ⊢[PRAAx] Qn := Prf.hyp1
            have hs_bd : Δs ⊢[PRAAx]
                le (pw two (Syn.shift K) * inst2 (pB (aw P bad)) s (pairT (Syn.shift Ω) (Syn.shift x)))
                  (Syn.shift G * Syn.shift Wtot) := by
              have h0 := (hnet.allOpen.wk.wk : Δs ⊢[PRAAx] _).impE Prf.hyp0
              have hW_s : Syn.shift Wtot = ap2 (sumF P) (Syn.shift Ω) (Syn.shift x) := by simp [Wtot, Syn.shift]
              rw [hW_s]; exact h0
            have es := sum_succ' (Γ := Δs) (pB (aw P bad)) s (pairT (Syn.shift Ω) (Syn.shift x))
            ipra_le sl ih + sl hs_bd with -𝔞 (pw two (Syn.shift K)) * natEq es
        simp only [Qn, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at mn
        exact mn
      have hcontra_le : Δ ⊢[PRAAx] le (pw two K * Wtot) (G * Nnet * Wtot) := by
        ipra_le 𝔞 (pw two K) * sl hW_le_UB + 𝔞 (pw two K) * sl hunion + sl hsum_net
      have hcontra_lt : Δ ⊢[PRAAx] lt (G * Nnet * Wtot) (pw two K * Wtot) := by
        have hW1_d : Δ ⊢[PRAAx] le one Wtot := hW1
        ipra_le sl hbeat * sl hW1_d + sl hbeat + sl hW1_d
      exact .botE _ (le_lt_absurd _ hcontra_le hcontra_lt)
  -- Since `ωs < Ω`, `netFailTest(ωs) = 0`:
  have hft0 : Γ ⊢[PRAAx] inst2 (netFailTest P bad) ωs (pairT Nnet x) ≐ zero :=
    hspec.andE₂.andE₁.impE hlt_Ω
  rw [netFailTest_at] at hft0
  have hmon0 : Γ ⊢[PRAAx] monus one (inst2 P ωs (sndT (pairT Nnet x))) ≐ zero :=
    le_antisymm (le_congr (.eqRefl _) hft0 (le_add_right _ _)) (zero_le _)
  have hoB0 : Γ ⊢[PRAAx] inst2 (oB bad) ωs (pairT Nnet x) ≐ zero :=
    le_antisymm (le_congr (.eqRefl _) hft0 (le_add_left _ _)) (zero_le _)
  have hP1 : Γ ⊢[PRAAx] le one (inst2 P ωs x) := by
    have eP : Γ ⊢[PRAAx] inst2 P ωs (sndT (pairT Nnet x)) ≐ inst2 P ωs x :=
      congrInst2 P (.eqRefl ωs) (snd_pair _ _)
    have h1 : Γ ⊢[PRAAx] le one (inst2 P ωs (sndT (pairT Nnet x))) := by
      have hm := Common.le_add_monus (Γ := Γ) one (inst2 P ωs (sndT (pairT Nnet x)))
      ipra_le sl hm with natEq hmon0
    exact le_congr (.eqRefl one) eP h1
  refine .andI hlt_Ω (.andI hP1 (.allI (.impI ?_)))
  let s := (var 0 : PTm (n + 1))
  let Δs : List (Fm PTm (n + 1)) := lt s (Syn.shift Nnet) :: Γ.map Fm.shift
  change Δs ⊢[PRAAx] _
  have hoB_sum : Δs ⊢[PRAAx]
      ap2 (sumF (rowB bad)) (Syn.shift Nnet) (pairT (Syn.shift ωs) (Syn.shift x)) ≐ zero := by
    have h0 := hoB0
    rw [inst2_oB] at h0
    have h1 : Γ ⊢[PRAAx] ap2 (sumF (rowB bad)) Nnet (pairT ωs x) ≐ zero :=
      (congrAp2 (sumF (rowB bad)) (fst_pair Nnet x).eqSymm
        (congrPairT (.eqRefl ωs) (snd_pair Nnet x).eqSymm)).eqTrans h0
    have hs := h1.shift
    simp only [Fm.shift, Fm.subst_eq, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_zero] at hs
    exact (hs.wk : Δs ⊢[PRAAx] _)
  have hrow0 : Δs ⊢[PRAAx] inst2 (rowB bad) s (pairT (Syn.shift ωs) (Syn.shift x)) ≐ zero :=
    sum_zero_elim (rowB bad) hoB_sum Prf.hyp0
  rw [inst2_rowB] at hrow0
  exact (congrInst3 bad (fst_pair _ _).eqSymm (.eqRefl s) (snd_pair _ _).eqSymm).eqTrans hrow0

end GroupedDeviationAndNetSelection

/-! ## Section 5: Double-Trim to Single-Trim Dilation-Net Stability & Prime-Band Disjointness -/

section DoubleTrimStabilityAndPrimeBands

/-- **Double-trim to single-trim interval inclusion (`openai_erh_main.tex` lines 2084–2086)**:
if `a + 2 τ ≤ v₀`, `v₀ + 2 τ ≤ b`, and `ad v v₀ ≤ τ`, then `a + τ ≤ v` and `v + τ ≤ b`. -/
theorem double_trim_band_transfer (a b v₀ v τ : PTm n)
    (hlo : Γ ⊢[PRAAx] le (a + two * τ) v₀)
    (hhi : Γ ⊢[PRAAx] le (v₀ + two * τ) b)
    (hdist : Γ ⊢[PRAAx] le (ad v v₀) τ) :
    Γ ⊢[PRAAx] le (a + τ) v ⋏ le (v + τ) b := by
  unfold ad at hdist
  have hm1 := Common.le_add_monus (Γ := Γ) v₀ v
  have hm2 := Common.le_add_monus (Γ := Γ) v v₀
  exact .andI
    (by ipra_le sl hlo + sl hm1 + sl hdist + 𝔞 (monus v v₀))
    (by ipra_le sl hhi + sl hm2 + sl hdist + 𝔞 (monus v₀ v))

/-- Closed-interval membership indicator `[lo ≤ v ∧ v ≤ hi] = leInd lo v · leInd v hi`. -/
def inBandInd (lo hi v : PTm n) : PTm n :=
  leInd lo v * leInd v hi

theorem inBandInd_mono (a b v₀ v τ : PTm n)
    (hdist : Γ ⊢[PRAAx] le (ad v v₀) τ) :
    Γ ⊢[PRAAx] le (inBandInd (a + two * τ) (monus b (two * τ)) v₀)
      (inBandInd (a + τ) (monus b τ) v) := by
  ipra_cases (lt_or_le v₀ (a + two * τ)) as [hbad1, hlo] with [hdist]
  · have e0 : (lt v₀ (a + two * τ) :: Γ) ⊢[PRAAx]
        inBandInd (a + two * τ) (monus b (two * τ)) v₀ ≐ zero :=
      (congrMul (leInd_of_gt hbad1) (.eqRefl _)).eqTrans (zero_mul _)
    exact le_congr e0.eqSymm (.eqRefl _) (zero_le _)
  · let Δ1 : List (Fm PTm n) := le (a + two * τ) v₀ :: Γ
    change Δ1 ⊢[PRAAx] _
    ipra_cases (lt_or_le b (v₀ + two * τ)) as [hbad2, hhi] with [hdist, hlo]
    · let Δ2 : List (Fm PTm n) := lt b (v₀ + two * τ) :: Δ1
      change Δ2 ⊢[PRAAx] _
      have hv0_gt : Δ2 ⊢[PRAAx] lt (monus b (two * τ)) v₀ := by
        ipra_cases (lt_or_le b (two * τ)) as [h2gt, h2b] with [hbad2, hlo]
        · have hm0 : (lt b (two * τ) :: Δ2) ⊢[PRAAx] monus b (two * τ) ≐ zero :=
            le_of_lt h2gt
          have hv1 : (lt b (two * τ) :: Δ2) ⊢[PRAAx] le one v₀ := by
            ipra_le sl h2gt + sl hlo + 𝔞 a + 𝔞 b
          exact lt_congr hm0.eqSymm (.eqRefl v₀) hv1
        · have heb := eq_add_of_le h2b
          ipra_le sl hbad2 with natEq heb
      have e0 : Δ2 ⊢[PRAAx] inBandInd (a + two * τ) (monus b (two * τ)) v₀ ≐ zero :=
        (congrMul (.eqRefl _) (leInd_of_gt hv0_gt)).eqTrans (mul_zero _)
      exact le_congr e0.eqSymm (.eqRefl _) (zero_le _)
    · let Δ2 : List (Fm PTm n) := le (v₀ + two * τ) b :: Δ1
      change Δ2 ⊢[PRAAx] _
      have htr := double_trim_band_transfer a b v₀ v τ hlo hhi hdist
      have hhi_mon : Δ2 ⊢[PRAAx] le v (monus b τ) := by
        have heb : Δ2 ⊢[PRAAx] (v + τ) + monus b (v + τ) ≐ b := (eq_add_of_le htr.andE₂).eqSymm
        have heτ : Δ2 ⊢[PRAAx] le τ b := by ipra_le sl htr.andE₂ + 𝔞 v
        have heb2 : Δ2 ⊢[PRAAx] τ + monus b τ ≐ b := (eq_add_of_le heτ).eqSymm
        ipra_le 𝔞 (monus b (v + τ)) with -natEq heb + natEq heb2
      have e1 : Δ2 ⊢[PRAAx] inBandInd (a + τ) (monus b τ) v ≐ one :=
        (congrMul (leInd_of_le htr.andE₁) (leInd_of_le hhi_mon)).eqTrans (one_mul one)
      have hle_L : Δ2 ⊢[PRAAx] le (inBandInd (a + two * τ) (monus b (two * τ)) v₀) one := by
        unfold inBandInd leInd
        have u1 := Common.monus_le_self (Γ := Δ2) one (sg (monus (a + two * τ) v₀))
        have u2 := Common.monus_le_self (Γ := Δ2) one (sg (monus v₀ (monus b (two * τ))))
        ipra_le sl u1 * 𝔞 (monus one (sg (monus v₀ (monus b (two * τ))))) + sl u2
      exact le_congr (.eqRefl _) e1.eqSymm hle_L

/-- Per-band inner indicator body `inBandInd (a(i, x) + m * τ) (monus (b(i, x)) (m * τ)) vp`,
over `0 = i`, `1 = ⟨⟨m, τ⟩, ⟨vp, x⟩⟩`. -/
def trimmedCellBody (a b : PTm 2) : PTm 2 :=
  let mt := fstT (var 1)
  let vx := sndT (var 1)
  let m := fstT mt
  let τ := sndT mt
  let vp := fstT vx
  let x := sndT vx
  let ai := Syn.subst ![var 0, x] a
  let bi := Syn.subst ![var 0, x] b
  inBandInd (ai + m * τ) (monus bi (m * τ)) vp

theorem trimmedCellBody_at (a b : PTm 2) (i m τ vp x : PTm n) :
    Γ ⊢[PRAAx] inst2 (trimmedCellBody a b) i (pairT (pairT m τ) (pairT vp x)) ≐
      inBandInd (inst2 a i x + m * τ) (monus (inst2 b i x) (m * τ)) vp := by
  let par := pairT (pairT m τ) (pairT vp x)
  have ha : Syn.subst ![i, par] (Syn.subst ![var 0, sndT (sndT (var 1))] a) =
      inst2 a i (sndT (sndT par)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hb : Syn.subst ![i, par] (Syn.subst ![var 0, sndT (sndT (var 1))] b) =
      inst2 b i (sndT (sndT par)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst2 (trimmedCellBody a b) i par =
      inBandInd (inst2 a i (sndT (sndT par)) + fstT (fstT par) * sndT (fstT par))
        (monus (inst2 b i (sndT (sndT par))) (fstT (fstT par) * sndT (fstT par)))
        (fstT (sndT par)) := by
    simp only [trimmedCellBody, inBandInd, leInd, sg, inst2, PTm.subst_mul, PTm.subst_add,
      PTm.subst_monus, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      subst_fstT, subst_sndT, Syn.subst_var, ha, hb]
    rfl
  rw [hrw]
  have em : Γ ⊢[PRAAx] fstT (fstT par) ≐ m := (fst_pair _ _).fstE
  have eτ : Γ ⊢[PRAAx] sndT (fstT par) ≐ τ := (fst_pair _ _).sndE
  have ev : Γ ⊢[PRAAx] fstT (sndT par) ≐ vp := (snd_pair _ _).fstE
  have ex : Γ ⊢[PRAAx] sndT (sndT par) ≐ x := (snd_pair _ _).sndE
  have eai : Γ ⊢[PRAAx] inst2 a i (sndT (sndT par)) ≐ inst2 a i x := congrInst2 a (.eqRefl i) ex
  have ebi : Γ ⊢[PRAAx] inst2 b i (sndT (sndT par)) ≐ inst2 b i x := congrInst2 b (.eqRefl i) ex
  have emt : Γ ⊢[PRAAx] fstT (fstT par) * sndT (fstT par) ≐ m * τ := congrMul em eτ
  exact congrMul
    (congrMonus (.eqRefl one) (Common.congrSg (congrMonus (congrAdd eai emt) ev)))
    (congrMonus (.eqRefl one) (Common.congrSg (congrMonus ev (congrMonus ebi emt))))

/-- Weighted band-count observable across `P_cnt` primes/samples and `I_cnt` lifted cells:
`trimmedBandSum w v a b (m, τ, s, P_cnt, I_cnt, x) = ∑_{p < P_cnt} w(p, x) · sg(∑_{i < I_cnt} inBand_m(i, v(p, s, x)))`,
where `m = 2` is doubly trimmed and `m = 1` is singly trimmed. -/
def trimmedPrimeBody (w : PTm 2) (v : PTm 3) (a b : PTm 2) : PTm 2 :=
  let mt := fstT (var 1)
  let six := sndT (var 1)
  let s := fstT six
  let ix := sndT six
  let Icnt := fstT ix
  let x := sndT ix
  let wp := Syn.subst ![var 0, x] w
  let vps := Syn.subst ![var 0, s, x] v
  wp * sg (ap2 (sumF (trimmedCellBody a b)) Icnt (pairT mt (pairT vps x)))

def trimmedBandSum (w : PTm 2) (v : PTm 3) (a b : PTm 2)
    (m τ s Pcnt Icnt x : PTm n) : PTm n :=
  ap2 (sumF (trimmedPrimeBody w v a b)) Pcnt
    (pairT (pairT m τ) (pairT s (pairT Icnt x)))

/-- **Double-trim to single-trim weighted prime-band sum transfer (`openai_erh_main.tex` lines 2084–2090)**:
if dilation `s` is within log-distance `τ` of net point `s_k` across all samples `p < P_cnt`
(`ad (v(p, s, x)) (v(p, s_k, x)) ≤ τ`), then
`trimmedBandSum w v a b 2 τ s_k P_cnt I_cnt x ≤ trimmedBandSum w v a b 1 τ s P_cnt I_cnt x`. -/
theorem double_trim_weighted_sum_transfer (w : PTm 2) (v : PTm 3) (a b : PTm 2)
    (τ sk s Pcnt Icnt x : PTm n)
    (hdist : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift Pcnt) ⟶
      le (ad (inst3 v (var 0) (Syn.shift s) (Syn.shift x))
             (inst3 v (var 0) (Syn.shift sk) (Syn.shift x)))
         (Syn.shift τ))) :
    Γ ⊢[PRAAx] le (trimmedBandSum w v a b two τ sk Pcnt Icnt x)
      (trimmedBandSum w v a b one τ s Pcnt Icnt x) := by
  unfold trimmedBandSum
  refine sum_le_params _ _ _ _ Pcnt (.allI (.impI ?_))
  let p := (var 0 : PTm (n + 1))
  let Δ : List (Fm PTm (n + 1)) := lt p (Syn.shift Pcnt) :: Γ.map Fm.shift
  change Δ ⊢[PRAAx] _
  have hp_dist : Δ ⊢[PRAAx]
      le (ad (inst3 v p (Syn.shift s) (Syn.shift x)) (inst3 v p (Syn.shift sk) (Syn.shift x)))
        (Syn.shift τ) :=
    (hdist.allOpen.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
  let par2 := pairT (pairT two (Syn.shift τ)) (pairT (Syn.shift sk) (pairT (Syn.shift Icnt) (Syn.shift x)))
  let par1 := pairT (pairT one (Syn.shift τ)) (pairT (Syn.shift s) (pairT (Syn.shift Icnt) (Syn.shift x)))
  have hs2 : Syn.shift (pairT (pairT two τ) (pairT sk (pairT Icnt x))) = par2 := by simp [par2, Syn.shift]
  have hs1 : Syn.shift (pairT (pairT one τ) (pairT s (pairT Icnt x))) = par1 := by simp [par1, Syn.shift]
  rw [hs2, hs1]
  have evalPrime : ∀ (m0 s0 : PTm (n + 1)),
      let pm := pairT (pairT m0 (Syn.shift τ)) (pairT s0 (pairT (Syn.shift Icnt) (Syn.shift x)))
      Δ ⊢[PRAAx] inst2 (trimmedPrimeBody w v a b) p pm ≐
        inst2 w p (Syn.shift x) *
          sg (ap2 (sumF (trimmedCellBody a b)) (Syn.shift Icnt)
            (pairT (pairT m0 (Syn.shift τ)) (pairT (inst3 v p s0 (Syn.shift x)) (Syn.shift x)))) := by
    intro m0 s0 pm
    have hw : Syn.subst ![p, pm] (Syn.subst ![var 0, sndT (sndT (sndT (var 1)))] w) =
        inst2 w p (sndT (sndT (sndT pm))) := by
      simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
    have hv : Syn.subst ![p, pm] (Syn.subst ![var 0, fstT (sndT (var 1)), sndT (sndT (sndT (var 1)))] v) =
        inst3 v p (fstT (sndT pm)) (sndT (sndT (sndT pm))) := by
      simp only [inst3, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
    have hrw : inst2 (trimmedPrimeBody w v a b) p pm =
        inst2 w p (sndT (sndT (sndT pm))) *
        sg (ap2 (sumF (trimmedCellBody a b)) (fstT (sndT (sndT pm)))
          (pairT (fstT pm) (pairT (inst3 v p (fstT (sndT pm)) (sndT (sndT (sndT pm)))) (sndT (sndT (sndT pm)))))) := by
      simp only [trimmedPrimeBody, sg, inst2, PTm.subst_mul, PTm.subst_monus, subst_ap2,
        subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, hw, hv]
      rfl
    rw [hrw]
    have emt : Δ ⊢[PRAAx] fstT pm ≐ pairT m0 (Syn.shift τ) := fst_pair _ _
    have es0 : Δ ⊢[PRAAx] fstT (sndT pm) ≐ s0 := (snd_pair _ _).fstE
    have eIc : Δ ⊢[PRAAx] fstT (sndT (sndT pm)) ≐ Syn.shift Icnt := (snd_pair _ _).sndE.fstE
    have ex : Δ ⊢[PRAAx] sndT (sndT (sndT pm)) ≐ Syn.shift x := (snd_pair _ _).sndE.sndE
    exact congrMul (congrInst2 w (.eqRefl p) ex)
      (Common.congrSg (congrAp2 (sumF (trimmedCellBody a b)) eIc
        (congrPairT emt (congrPairT (congrInst3 v (.eqRefl p) es0 ex) ex))))
  have eL := evalPrime two (Syn.shift sk)
  have eR := evalPrime one (Syn.shift s)
  have hcell_le : Δ ⊢[PRAAx]
      le (ap2 (sumF (trimmedCellBody a b)) (Syn.shift Icnt)
          (pairT (pairT two (Syn.shift τ)) (pairT (inst3 v p (Syn.shift sk) (Syn.shift x)) (Syn.shift x))))
        (ap2 (sumF (trimmedCellBody a b)) (Syn.shift Icnt)
          (pairT (pairT one (Syn.shift τ)) (pairT (inst3 v p (Syn.shift s) (Syn.shift x)) (Syn.shift x)))) := by
    refine sum_le_params _ _ _ _ (Syn.shift Icnt) (.allI (.impI ?_))
    let i := (var 0 : PTm (n + 1 + 1))
    let Δi : List (Fm PTm (n + 1 + 1)) := lt i (Syn.shift (Syn.shift Icnt)) :: Δ.map Fm.shift
    change Δi ⊢[PRAAx] _
    have hp_dist' : Δi ⊢[PRAAx]
        le (ad (inst3 v (Syn.shift p) (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift x)))
               (inst3 v (Syn.shift p) (Syn.shift (Syn.shift sk)) (Syn.shift (Syn.shift x))))
           (Syn.shift (Syn.shift τ)) := by
      have hs := hp_dist.shift
      simp only [Fm.shift, subst_le] at hs
      have h1 : Δi ⊢[PRAAx]
          le (Syn.shift (ad (inst3 v p (Syn.shift s) (Syn.shift x)) (inst3 v p (Syn.shift sk) (Syn.shift x))))
            (Syn.shift (Syn.shift τ)) := hs.wk
      have h3 : ∀ (s0 : PTm (n + 1)),
          Syn.shift (inst3 v p s0 (Syn.shift x)) = inst3 v (Syn.shift p) (Syn.shift s0) (Syn.shift (Syn.shift x)) := by
        intro s0; simp only [inst3, Syn.shift, Syn.subst_subst]
        congr 1; funext k; fin_cases k <;> simp [Syn.subst_subst]
      have hrw1 : Syn.shift (ad (inst3 v p (Syn.shift s) (Syn.shift x)) (inst3 v p (Syn.shift sk) (Syn.shift x))) =
          ad (inst3 v (Syn.shift p) (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift x)))
             (inst3 v (Syn.shift p) (Syn.shift (Syn.shift sk)) (Syn.shift (Syn.shift x))) := by
        change Syn.subst (fun i => var i.succ) (ad _ _) = _
        simp only [ad, PTm.subst_add, PTm.subst_monus]
        exact congrArg₂ (· + ·)
          (congrArg₂ monus (h3 (Syn.shift s)) (h3 (Syn.shift sk)))
          (congrArg₂ monus (h3 (Syn.shift sk)) (h3 (Syn.shift s)))
      rw [hrw1] at h1
      exact h1
    simp only [shift_pairT]
    have hv_sk : Syn.shift (inst3 v p (Syn.shift sk) (Syn.shift x)) =
        inst3 v (Syn.shift p) (Syn.shift (Syn.shift sk)) (Syn.shift (Syn.shift x)) := by
      simp only [inst3, Syn.shift, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp [Syn.subst_subst]
    have hv_s : Syn.shift (inst3 v p (Syn.shift s) (Syn.shift x)) =
        inst3 v (Syn.shift p) (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift x)) := by
      simp only [inst3, Syn.shift, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp [Syn.subst_subst]
    have h2 : Syn.shift (two : PTm (n + 1)) = two := by simp [Syn.shift, two, one]
    have h1s : Syn.shift (one : PTm (n + 1)) = one := by simp [Syn.shift, one]
    rw [hv_sk, hv_s, h2, h1s]
    have ecL := trimmedCellBody_at (Γ := Δi) a b i two (Syn.shift (Syn.shift τ))
      (inst3 v (Syn.shift p) (Syn.shift (Syn.shift sk)) (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift x))
    have ecR := trimmedCellBody_at (Γ := Δi) a b i one (Syn.shift (Syn.shift τ))
      (inst3 v (Syn.shift p) (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift x))
    have e1mul : Δi ⊢[PRAAx] one * Syn.shift (Syn.shift τ) ≐ Syn.shift (Syn.shift τ) := one_mul _
    have ecR' : Δi ⊢[PRAAx]
        inst2 (trimmedCellBody a b) i
          (pairT (pairT one (Syn.shift (Syn.shift τ)))
            (pairT (inst3 v (Syn.shift p) (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift x)))
              (Syn.shift (Syn.shift x)))) ≐
        inBandInd (inst2 a i (Syn.shift (Syn.shift x)) + Syn.shift (Syn.shift τ))
          (monus (inst2 b i (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift τ)))
          (inst3 v (Syn.shift p) (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift x))) :=
      ecR.eqTrans (congrMul
        (congrMonus (.eqRefl one) (Common.congrSg (congrMonus (congrAdd (.eqRefl _) e1mul) (.eqRefl _))))
        (congrMonus (.eqRefl one) (Common.congrSg (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) e1mul)))))
    exact le_congr ecL.eqSymm ecR'.eqSymm
      (inBandInd_mono (inst2 a i (Syn.shift (Syn.shift x))) (inst2 b i (Syn.shift (Syn.shift x)))
        (inst3 v (Syn.shift p) (Syn.shift (Syn.shift sk)) (Syn.shift (Syn.shift x)))
        (inst3 v (Syn.shift p) (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift x)))
        (Syn.shift (Syn.shift τ)) hp_dist')
  have hsg_le : Δ ⊢[PRAAx]
      le (sg (ap2 (sumF (trimmedCellBody a b)) (Syn.shift Icnt)
            (pairT (pairT two (Syn.shift τ)) (pairT (inst3 v p (Syn.shift sk) (Syn.shift x)) (Syn.shift x)))))
         (sg (ap2 (sumF (trimmedCellBody a b)) (Syn.shift Icnt)
            (pairT (pairT one (Syn.shift τ)) (pairT (inst3 v p (Syn.shift s) (Syn.shift x)) (Syn.shift x))))) := by
    ipra_cases (zero_or_succ (ap2 (sumF (trimmedCellBody a b)) (Syn.shift Icnt)
        (pairT (pairT two (Syn.shift τ)) (pairT (inst3 v p (Syn.shift sk) (Syn.shift x)) (Syn.shift x)))))
      as [hA0, hAs] with [hcell_le]
    · exact le_congr ((Common.congrSg hA0).eqTrans sg_zero).eqSymm (.eqRefl _) (zero_le _)
    · have hB1 := le_trans (Common.one_le_of_pos hAs) hcell_le
      have hBs := Common.pos_of_one_le hB1
      exact le_congr ((Common.congrSg hAs).eqTrans (sg_succ _)).eqSymm
        ((Common.congrSg hBs).eqTrans (sg_succ _)).eqSymm (le_refl one)
  exact le_congr eL.eqSymm eR.eqSymm (mul_le_mul_left (inst2 w p (Syn.shift x)) hsg_le)

/-- **Uniform Dilation-Net Lower Bound (`openai_erh_main.tex` lines 2083–2090)**:
combining `simultaneous_net_witness` (with any failure indicator `bad(ω, k, x)` whose vanishing
certifies `target ≤ trimmedBandSum₂(ω, s_k)`) with `double_trim_weighted_sum_transfer` yields an
explicit realization `ω_⋆ < Ω` (`1 ≤ P(ω_⋆, x)`) at which EVERY dilation `s` within log-distance `τ`
of ANY net point `k < N_net` satisfies `target ≤ trimmedBandSum₁(ω_⋆, s)`! -/
theorem uniform_dilation_net_lower_bound (P w : PTm 2) (v : PTm 3) (aFam bFam : PTm 2)
    (netPt : PTm 2) (bad : PTm 3) (Ω Nnet G K target τ s Pcnt Icnt x : PTm n)
    (hW1 : Γ ⊢[PRAAx] le one (ap2 (sumF P) Ω x))
    (hbad_cert : Γ ⊢[PRAAx] .all (.all (
      (inst3 bad (var 1) (var 0) (Syn.shift (Syn.shift x)) ≐ zero) ⟶
      le (Syn.shift (Syn.shift target))
        (trimmedBandSum w v aFam bFam two (Syn.shift (Syn.shift τ))
          (inst2 netPt (var 0) (Syn.shift (Syn.shift x)))
          (Syn.shift (Syn.shift Pcnt)) (Syn.shift (Syn.shift Icnt))
          (pairT (var 1) (Syn.shift (Syn.shift x)))))))
    (hconc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift Nnet) ⟶
      le (pw two (Syn.shift K) * inst2 (pB (aw P bad)) (var 0) (pairT (Syn.shift Ω) (Syn.shift x)))
        (Syn.shift G * ap2 (sumF P) (Syn.shift Ω) (Syn.shift x))))
    (hbeat : Γ ⊢[PRAAx] lt (G * Nnet) (pw two K))
    {k : PTm n} (hk : Γ ⊢[PRAAx] lt k Nnet)
    (hcover : let ωs := netWitness P bad Ω Nnet x
      Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift Pcnt) ⟶
        le (ad (inst3 v (var 0) (Syn.shift s) (Syn.shift (pairT ωs x)))
               (inst3 v (var 0) (Syn.shift (inst2 netPt k x)) (Syn.shift (pairT ωs x))))
           (Syn.shift τ))) :
    let ωs := netWitness P bad Ω Nnet x
    Γ ⊢[PRAAx] lt ωs Ω ⋏ le one (inst2 P ωs x) ⋏
      le target (trimmedBandSum w v aFam bFam one τ s Pcnt Icnt (pairT ωs x)) := by
  intro ωs
  have hwit := simultaneous_net_witness P bad Ω Nnet G K x hW1 hconc hbeat
  have hbad_k : Γ ⊢[PRAAx] inst3 bad ωs k x ≐ zero := by
    have h1 := Prf.allE k hwit.andE₂.andE₂
    simp only [Fm.subst_imp, subst_lt, Fm.subst_eq, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h1
    have hrw : Syn.subst (Syn.inst k) (inst3 bad (Syn.shift ωs) (var 0) (Syn.shift x)) =
        inst3 bad ωs k x := by
      simp only [inst3, Syn.subst_subst]
      congr 1; funext j; fin_cases j <;> simp [Syn.inst_zero, Syn.subst_inst_shift]
    rw [hrw] at h1
    exact h1.impE hk
  -- Instantiate `hbad_cert` at `ωs` and `k`:
  have hcert1 := Prf.allE ωs hbad_cert
  simp only [Fm.subst_all] at hcert1
  have hcert2 := Prf.allE k hcert1
  have hdouble_ge : Γ ⊢[PRAAx]
      le target (trimmedBandSum w v aFam bFam two τ (inst2 netPt k x) Pcnt Icnt (pairT ωs x)) := by
    -- Unfold the double substitution `Syn.inst k ∘ Syn.up (Syn.inst ωs)`:
    have hsub : ∀ (u : PTm n),
        Syn.subst (Syn.inst k) (Syn.subst (Syn.up (Syn.inst ωs)) (Syn.shift (Syn.shift u))) = u := by
      intro u
      have h1 : Syn.subst (Syn.up (Syn.inst ωs)) (Syn.shift (Syn.shift u)) = Syn.shift u := by
        simp only [Syn.shift, Syn.subst_subst]
        congr 1
      rw [h1]
      exact Syn.subst_inst_shift k u
    simp only [Fm.subst_imp, Fm.subst_eq, subst_le, ConciseIPRA.PTm.subst_zero] at hcert2
    have hlhs : Syn.subst (Syn.inst k) (Syn.subst (Syn.up (Syn.inst ωs))
        (inst3 bad (var 1) (var 0) (Syn.shift (Syn.shift x)))) = inst3 bad ωs k x := by
      simp only [inst3, Syn.subst_subst]
      congr 1; funext j; fin_cases j
      · simp [Syn.up, Syn.inst_zero, Syn.subst_inst_shift]
      · simp [Syn.up, Syn.inst_zero]
      · dsimp; rw [← Syn.subst_subst]; exact hsub x
    have hrhs : Syn.subst (Syn.inst k) (Syn.subst (Syn.up (Syn.inst ωs))
        (trimmedBandSum w v aFam bFam two (Syn.shift (Syn.shift τ))
          (inst2 netPt (var 0) (Syn.shift (Syn.shift x)))
          (Syn.shift (Syn.shift Pcnt)) (Syn.shift (Syn.shift Icnt))
          (pairT (var 1) (Syn.shift (Syn.shift x))))) =
        trimmedBandSum w v aFam bFam two τ (inst2 netPt k x) Pcnt Icnt (pairT ωs x) := by
      have hnet_eq : Syn.subst (Syn.inst k) (Syn.subst (Syn.up (Syn.inst ωs))
          (inst2 netPt (var 0) (Syn.shift (Syn.shift x)))) = inst2 netPt k x := by
        simp only [inst2, Syn.subst_subst]
        congr 1; funext j; fin_cases j
        · simp [Syn.up, Syn.inst_zero]
        · dsimp; rw [← Syn.subst_subst]; exact hsub x
      have hv1 : Syn.subst (Syn.inst k) (Syn.subst (Syn.up (Syn.inst ωs)) (var 1)) = ωs := by
        simp [Syn.up, Syn.inst_zero, Syn.subst_inst_shift]
      simp only [trimmedBandSum, subst_ap2, subst_pairT, two, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, hsub τ, hsub Pcnt, hsub Icnt,
        hsub x, hv1, hnet_eq]
    rw [hlhs, hsub target, hrhs] at hcert2
    exact hcert2.impE hbad_k
  have htrans := double_trim_weighted_sum_transfer w v aFam bFam τ (inst2 netPt k x) s Pcnt Icnt (pairT ωs x) hcover
  exact .andI hwit.andE₁ (.andI hwit.andE₂.andE₁ (le_trans hdouble_ge htrans))

/-- **Single-Group Prime-Band Cell Disjointness (`RH-PRIME-BANDS.md` lines 368–386)**:
for period base `q ≥ 2`, prime cap `B`, common dilation numerator `s`, and any enlarged
neighborhood `[L, U]` satisfying `B · U < (B + 1) · L`, if two primes `p, r ≤ B` have `q`-power
lifts landing in `[L, U]` (`L ≤ s · p · q^a ≤ U` and `L ≤ s · r · q^b ≤ U`), then **`p ≐ r`**,
so distinct primes `p ≠ r ≤ B` depend on disjoint random cell variables (`G = 1`). -/
theorem prime_band_disjoint_cells (p r B q a b s L U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] prime r)
    (hpB : Γ ⊢[PRAAx] le p B) (hrB : Γ ⊢[PRAAx] le r B)
    (h1 : Γ ⊢[PRAAx] le L (s * (p * pw q a))) (h2 : Γ ⊢[PRAAx] le (s * (p * pw q a)) U)
    (h3 : Γ ⊢[PRAAx] le L (s * (r * pw q b))) (h4 : Γ ⊢[PRAAx] le (s * (r * pw q b)) U)
    (hnarrow : Γ ⊢[PRAAx] lt (B * U) (succ B * L)) :
    Γ ⊢[PRAAx] p ≐ r := by
  ipra_cases (eq_or_ne r p) as [heq, hne] with [hp, hr, hpB, hrB, h1, h2, h3, h4, hnarrow]
  · exact heq.eqSymm
  · have hsep := PrimePowerProximity.separate p r B q a b hp hr hne hpB hrB
    unfold PrimePowerProximity.apart at hsep
    ipra_cases hsep as [hl, hrr] with [h1, h2, h3, h4, hnarrow]
    · refine .botE _ (not_succ_le_self zero _ ?_)
      ipra_le 𝔞 s * sl hl + 𝔞 (succ B) * sl h1 + 𝔞 B * sl h4 + sl hnarrow
    · refine .botE _ (not_succ_le_self zero _ ?_)
      ipra_le 𝔞 s * sl hrr + 𝔞 (succ B) * sl h3 + 𝔞 B * sl h2 + sl hnarrow

end DoubleTrimStabilityAndPrimeBands

end LeanProofs.IPRA.Probability.IndependentConcentration
