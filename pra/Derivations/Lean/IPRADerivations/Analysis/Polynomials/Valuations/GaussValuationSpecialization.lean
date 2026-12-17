import IPRADerivations.Analysis.Polynomials.Valuations.ExtendedRationalValuation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Foundations.GapDecision

/-!
# Constructive Gauss Valuation, Newton Polygon Slopes, and Specialization in iPRA

This module builds constructive Gauss valuation theory over extended nonnegative
rational valuations `ℚ≥0 ∪ {∞}` inside iPRA (`Prf PRAAx`):

0. Generic bounded minimum `valMinOver` and largest-index minimizing search
   `valArgminLast` (dual to `valArgmin` with largest-index tie-breaking), plus
   strict cancellation / addition helpers on `ℚ≥0 ∪ {∞}`.
1. Constructive Gauss valuation `gaussVal f m x sNum sDen` at nonnegative
   rational slope `s = sNum / sDen` (`sDen ≥ 1`), extremal minimizing indices
   `gaussMinIdx` and `gaussMaxIdx`, horizontal Newton segment length
   `gaussSegLen`, strict dominance outside `[gaussMinIdx, gaussMaxIdx]`, and
   uniqueness criteria.
2. Slope geometry & Newton polygon concavity: monotonicity in `s`, constant
   shift invariance, supporting-line inequalities, and the slope-break bracket
   `gaussMaxIdx(s₂) ≤ gaussMinIdx(s₁)` for `s₁ < s₂`.
3. Ultrametric Gauss's Lemma for Cauchy products (`cauchyMask`, `cauchyTermVal`,
   `cauchyMin`): multiplicativity of `gaussVal`, additivity of `gaussMinIdx`,
   `gaussMaxIdx`, and `gaussSegLen`, plus explicit formulas for linear factors
   `c₀ + c₁ X`.
4. Specialization & Newton Root-Slope Theorem (`gauss_specialize_ge`,
   `gauss_specialize_eq_of_unique`, `gauss_root_implies_slope_break`) and
   finite-family averaging / slack bounds (`gauss_family_sum_le`,
   `gauss_family_avg_min_witness`, `gauss_family_avg_max_witness`,
   `gauss_family_sum_le_split_upper`, `gauss_family_pointwise_slack`).
5. Concrete instantiation to extended `p`-adic valuations on `ℕ` (`padicExtVal`)
   and coded integers (`zCode*`, `zPadicExtVal`), integer polynomial evaluation
   `zPolyEval` / `zPolyHomEval`, and Cauchy product multiplicativity
   `zPolyCauchyCoeff`.

All constructions and proofs stay outside `GRH/` with zero `GRH` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations

open_ipra exports
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_one val_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (val_add_ge val_add_eq le_val_of_dvd dvd_of_le_val)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_val subst_dvd)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_mul zabs_neg)
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Helper Bindings, Arithmetic Helpers & Generic Minimum -/

private theorem gvs_subst_up_shift {m k : ℕ} (σ : Fin m → PTm k) (t : PTm m) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i => var i.succ) t) =
      Syn.subst (fun i => var i.succ) (Syn.subst σ t) := by
  change Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t)
  rw [Syn.subst_shift, Syn.shift_subst]; simp

private theorem gvs_subst_up_shift' {m k : ℕ} (σ : Fin m → PTm k) (t : PTm m) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) :=
  gvs_subst_up_shift σ t

private theorem gvs_subst_inst_shift {m : ℕ} (a : PTm m) (t : PTm m) :
    Syn.subst (Syn.inst a) (Syn.subst (fun i => var i.succ) t) = t :=
  Syn.subst_inst_shift a t

private theorem gvs_subst_neg {k : ℕ} (σ : Fin n → PTm k) (φ : Fm PTm n) :
    (neg φ).subst σ = neg (φ.subst σ) := by
  simp [neg, Fm.subst_imp, Fm.subst_bot]

private theorem gvs_up_zero {m k : ℕ} (σ : Fin m → PTm k) :
    Syn.up σ 0 = var 0 := rfl

private theorem gvs_up_inst_one {m : ℕ} (a : PTm m) :
    Syn.up (Syn.inst a) (1 : Fin (m + 2)) = Syn.shift a := by
  rw [Syn.up_one, Syn.inst_zero]

private theorem gvs_up2_var1 {m : ℕ} (a : PTm m) :
    Syn.up (Syn.up (Syn.inst a)) (1 : Fin (m + 3)) = var 1 := by
  rw [Syn.up_one, Syn.up_zero]
  simp only [Syn.shift, Syn.subst_var]
  exact congrArg var (Fin.ext (by
    change (0 : Fin (m + 2)).val + 1 = 1 % (m + 3)
    rw [Fin.val_zero, Nat.mod_eq_of_lt (by omega)]))

private theorem gvs_up2_var2 {m : ℕ} (a : PTm m) :
    Syn.up (Syn.up (Syn.inst a)) (2 : Fin (m + 3)) = Syn.shift (Syn.shift a) := by
  have h2 : (2 : Fin (m + 3)) = Fin.succ (1 : Fin (m + 2)) := Fin.ext (by
    have h1 : (1 : Fin (m + 2)).val = 1 % (m + 2) := rfl
    change 2 % (m + 3) = (1 : Fin (m + 2)).val + 1
    rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
  rw [h2, Syn.up_succ, Syn.up_one, Syn.inst_zero]

private theorem gvs_shift_var0 {m : ℕ} :
    Syn.subst (fun i : Fin (m + 1) => var i.succ) (var 0 : PTm (m + 1)) = (var 1 : PTm (m + 2)) := by
  rw [Syn.subst_var]
  exact congrArg var (Fin.ext (by
    change (0 : Fin (m + 1)).val + 1 = 1 % (m + 2)
    rw [Fin.val_zero, Nat.mod_eq_of_lt (by omega)]))

private theorem gvs_shift_var1 {m : ℕ} :
    Syn.subst (fun i : Fin (m + 2) => var i.succ) (var 1 : PTm (m + 2)) = (var 2 : PTm (m + 3)) := by
  rw [Syn.subst_var]
  exact congrArg var (Fin.ext (by
    have h1 : (1 : Fin (m + 2)).val = 1 % (m + 2) := rfl
    change (1 : Fin (m + 2)).val + 1 = 2 % (m + 3)
    rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]))

private theorem gvs_cast_fm {φ ψ : Fm PTm n} (heq : φ = ψ) (h : Γ ⊢[PRAAx] φ) : Γ ⊢[PRAAx] ψ :=
  heq ▸ h

private theorem gvs_subst_prime {k : ℕ} (σ : Fin n → PTm k) (p : PTm n) :
    (prime p).subst σ = prime (Syn.subst σ p) := by
  simp only [prime, two, one, Fm.subst_and, Fm.subst_all, Fm.subst_imp, subst_le, subst_lt,
    gvs_subst_neg, subst_dvd, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, gvs_up_zero, gvs_subst_up_shift']

private theorem gvs_prime_shift {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ.map Fm.shift ⊢[PRAAx] prime (Syn.shift p) :=
  gvs_cast_fm (by simp only [Fm.shift, Syn.shift, gvs_subst_prime]) hp.shift

private theorem gvs_subst_pw {k : ℕ} (σ : Fin n → PTm k) (a m : PTm n) :
    Syn.subst σ (pw a m) = pw (Syn.subst σ a) (Syn.subst σ m) :=
  subst_ap2 σ powF m a

private theorem gvs_with_hyp0 {φ ψ : Fm PTm n} {Δ : List (Fm PTm n)}
    (h : ((φ :: Δ) ⊢[PRAAx] φ) → ((φ :: Δ) ⊢[PRAAx] ψ)) :
    (φ :: Δ) ⊢[PRAAx] ψ :=
  h Prf.hyp0

private theorem gvs_lt_trans {a b c : PTm n}
    (h₁ : Γ ⊢[PRAAx] lt a b) (h₂ : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] lt a c :=
  lt_of_le_of_lt (le_of_lt h₁) h₂

private theorem congrInst2 (g : PTm 2) {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] inst2 g a b ≐ inst2 g a' b' := by
  ipra_congr (inst2 g (var 0) (var 1) : PTm 2) with [ha, hb]

private theorem congrValFin {a a' d d' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] valFin a d ≐ valFin a' d' := by
  ipra_congr (valFin (var 0) (var 1) : PTm 2) with [ha, hd]

private theorem congrValAdd {u u' v v' : PTm n}
    (hu : Γ ⊢[PRAAx] u ≐ u') (hv : Γ ⊢[PRAAx] v ≐ v') :
    Γ ⊢[PRAAx] valAdd u v ≐ valAdd u' v' := by
  ipra_congr (valAdd (var 0) (var 1) : PTm 2) with [hu, hv]

private theorem congrValNatMul {k k' v v' : PTm n}
    (hk : Γ ⊢[PRAAx] k ≐ k') (hv : Γ ⊢[PRAAx] v ≐ v') :
    Γ ⊢[PRAAx] valNatMul k v ≐ valNatMul k' v' := by
  ipra_congr (valNatMul (var 0) (var 1) : PTm 2) with [hk, hv]

private theorem gvs_one_le_mul {a b : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) :=
  le_congr (one_mul one) (.eqRefl (a * b)) (Common.mul_le_mul ha hb)

private theorem gvs_prime_ge_two {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le two p :=
  prime_two hp

private theorem gvs_lt_succ_self (a : PTm n) :
    Γ ⊢[PRAAx] lt a (succ a) :=
  Order.lt_succ_of_le (le_refl a)

private theorem gvs_le_or_lt (a b : PTm n) :
    Γ ⊢[PRAAx] le a b ⋎ lt b a :=
  .orE (lt_or_le b a) (.orI₂ Prf.hyp0) (.orI₁ Prf.hyp0)

private theorem gvs_le_or_le (a b : PTm n) :
    Γ ⊢[PRAAx] le a b ⋎ le b a :=
  .orE (lt_or_le a b) (.orI₁ (le_of_lt Prf.hyp0)) (.orI₂ Prf.hyp0)

private theorem gvs_add_lt_add_of_lt_of_le {a b c d : PTm n}
    (h₁ : Γ ⊢[PRAAx] lt a b) (h₂ : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] lt (a + c) (b + d) :=
  le_congr (by ipra_ring) (.eqRefl (b + d)) (Common.add_le_add h₁ h₂)

private theorem gvs_le_pred_of_lt {a b : PTm n}
    (ha : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] le a (pred b) := by
  have hb : Γ ⊢[PRAAx] le one b := lt_of_le_of_lt (zero_le a) ha
  exact Order.le_of_lt_succ (lt_congr (.eqRefl a) (Common.pos_of_one_le hb) ha)

private theorem gvs_add_eq_succ_pred_left {a : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (b : PTm n) :
    Γ ⊢[PRAAx] le one (a + b) :=
  le_trans ha (le_add_right a b)

private theorem gvs_valLE_of_eq {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] valLE u v :=
  (valEq_of_eq h).andE₁

private theorem gvs_valIsInf_of_eq_inf {u : PTm n} (h : Γ ⊢[PRAAx] u ≐ valInf) :
    Γ ⊢[PRAAx] valIsInf u :=
  .impE (valIsInf_congr h.eqSymm) valInf_isInf

private theorem gvs_valLT_inf {u v : PTm n}
    (hu : Γ ⊢[PRAAx] valIsFin u) (hv : Γ ⊢[PRAAx] valIsInf v) :
    Γ ⊢[PRAAx] valLT u v :=
  .andI hu (.orI₁ hv)

private theorem gvs_valNatMul_zero_right (k : PTm n) :
    Γ ⊢[PRAAx] valEq (valNatMul k valZero) valZero := by
  have h1 := valNatMul_valFin (Γ := Γ) k zero (le_refl one)
  have h2 := valEq_valFin (Γ := Γ) (k * zero) one zero one (le_refl one) (le_refl one) (by ipra_ring)
  exact valEq_trans h1 h2

private theorem gvs_valAdd_four_swap (a b c d : PTm n) :
    Γ ⊢[PRAAx] valEq (valAdd (valAdd a b) (valAdd c d))
      (valAdd (valAdd a c) (valAdd b d)) := by
  have h1 := valAdd_assoc (Γ := Γ) a b (valAdd c d)
  have h2 := valEq_trans (valEq_symm (valAdd_assoc (Γ := Γ) b c d))
    (valEq_trans (valAdd_congr (valAdd_comm b c) (valEq_refl d)) (valAdd_assoc c b d))
  have h3 := valEq_trans h1 (valAdd_congr (valEq_refl a) h2)
  exact valEq_trans h3 (valEq_symm (valAdd_assoc a c (valAdd b d)))

theorem valAdd_cancel_lt_right {u v c : PTm n}
    (hc : Γ ⊢[PRAAx] valIsFin c) (h : Γ ⊢[PRAAx] valLT (valAdd u c) (valAdd v c)) :
    Γ ⊢[PRAAx] valLT u v := by
  have _ := hc
  ipra_cases (valLE_or_valLT v u) as [hvu, huv] with [h]
  · exact .botE _ (valLE_and_valLT_absurd (valAdd_mono hvu (valLE_refl c)) h)
  · exact huv

theorem valAdd_lt_add_of_le_left {u₁ v₁ u₂ v₂ : PTm n}
    (hu₂ : Γ ⊢[PRAAx] valIsFin u₂) (h₁ : Γ ⊢[PRAAx] valLT u₁ v₁) (h₂ : Γ ⊢[PRAAx] valLE u₂ v₂) :
    Γ ⊢[PRAAx] valLT (valAdd u₁ u₂) (valAdd v₁ v₂) :=
  valLT_of_lt_of_le (valAdd_lt_left u₂ hu₂ h₁) (valAdd_mono (valLE_refl v₁) h₂)

theorem valAdd_lt_add_of_le_right {u₁ v₁ u₂ v₂ : PTm n}
    (hu₁ : Γ ⊢[PRAAx] valIsFin u₁) (h₁ : Γ ⊢[PRAAx] valLE u₁ v₁) (h₂ : Γ ⊢[PRAAx] valLT u₂ v₂) :
    Γ ⊢[PRAAx] valLT (valAdd u₁ u₂) (valAdd v₁ v₂) :=
  valLT_of_lt_of_le (valAdd_lt_right u₁ hu₁ h₂) (valAdd_mono h₁ (valLE_refl v₂))

private def valMinOverStep (f : PTm 2) : PTm 3 :=
  valMin (var 1) (inst2 f (var 0) (var 2))

/-- Minimum `min_{i < m} f(i, x)` over extended valuations `ℚ≥0 ∪ {∞}`,
returning `valInf` when `m = 0`. -/
def valMinOver (f : PTm 2) (m x : PTm n) : PTm n :=
  ap2 (rec2 valInf (valMinOverStep f)) m x

@[simp] theorem subst_valMinOver {m : ℕ} (σ : Fin n → PTm m) (f : PTm 2) (k x : PTm n) :
    Syn.subst σ (valMinOver f k x) = valMinOver f (Syn.subst σ k) (Syn.subst σ x) := by
  simp [valMinOver, subst_ap2]

theorem valMinOver_zero (f : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] valMinOver f zero x ≐ valInf := by
  simpa [valMinOver, subst_valInf] using rec2_zero (Γ := Γ) valInf (valMinOverStep f) x

theorem valMinOver_succ (f : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] valMinOver f (succ k) x ≐ valMin (valMinOver f k x) (inst2 f k x) := by
  have h := rec2_succ (Γ := Γ) valInf (valMinOverStep f) k x
  simp only [valMinOverStep, subst_valMin, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h

theorem valMinOver_le (f : PTm 2) {i m : PTm n} (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] valLE (valMinOver f m x) (inst2 f i x) := by
  have himp : Γ ⊢[PRAAx] lt i m ⟶ valLE (valMinOver f m x) (inst2 f i x) := by
    ipra_induct m using [subst_lt, subst_valLE, subst_inst2, subst_valMinOver]
    · ipra_enter [hi0] using [subst_lt, subst_valLE, subst_inst2, subst_valMinOver]
      exact lt_zero_absurd _ hi0
    · ipra_step [ih] using [subst_lt, subst_valLE, subst_inst2, subst_valMinOver]
      ipra_scope k sh Δ shifting [i, x]
      ipra_enter [hi'] with [ih] using [subst_lt, subst_valLE, subst_inst2, subst_valMinOver,
        gvs_subst_up_shift]
      ipra_cases (Order.lt_succ_cases hi') as [hilt, hieq] with [ih]
      · have hsub := ih.impE hilt
        have hstep := valLE_trans (valMin_le_left (valMinOver f k x') (inst2 f k x')) hsub
        exact valLE_congr (valEq_symm (valEq_of_eq (valMinOver_succ f k x'))) (valEq_refl _) hstep
      · have hcong := congrInst2 f hieq.eqSymm (.eqRefl x')
        have hstep := valLE_trans (valMin_le_right (valMinOver f k x') (inst2 f k x'))
          (gvs_valLE_of_eq hcong)
        exact valLE_congr (valEq_symm (valEq_of_eq (valMinOver_succ f k x'))) (valEq_refl _) hstep
  exact himp.impE hi

theorem valMinOver_ge (f : PTm 2) {m v : PTm n} (x : PTm n)
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (Syn.shift v) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] valLE v (valMinOver f m x) := by
  ipra_induct_upto m using [subst_valLE, subst_valMinOver, gvs_subst_up_shift]
  · exact valLE_congr (valEq_refl _) (valEq_symm (valEq_of_eq (valMinOver_zero f x)))
      (valLE_inf_right v valInf_isInf)
  · ipra_step [ih, hi] using [subst_valLE, subst_valMinOver, gvs_subst_up_shift]
    ipra_scope k sh Δ shifting [v, x]
    have hk := hall.allOpen.wk2.impE hi
    exact valLE_congr (valEq_refl v') (valEq_symm (valEq_of_eq (valMinOver_succ f k x')))
      (valLE_min ih hk)

theorem valMinOver_eq_valArgmin (f : PTm 2) {m : PTm n} (x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] valEq (valMinOver f m x) (inst2 f (valArgmin f m x) x) := by
  refine .andI (valMinOver_le f x (valArgmin_lt f x hm)) ?_
  refine valMinOver_ge f x ?_
  ipra_enter [hi] using [subst_valLE, subst_inst2, subst_valArgmin, gvs_subst_up_shift]
  exact valArgmin_le f (Syn.shift x) hi

theorem valMinOver_lt_of_all (f : PTm 2) {m v : PTm n} (x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLT (Syn.shift v) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] valLT v (valMinOver f m x) := by
  have hj := valArgmin_lt f x hm
  have hinst : Γ ⊢[PRAAx] lt (valArgmin f m x) m ⟶
      valLT v (inst2 f (valArgmin f m x) x) := by
    simpa only [Fm.subst_imp, subst_lt, subst_valLT, subst_inst2,
      Syn.subst_var, Syn.inst_zero, gvs_subst_inst_shift, Syn.shift] using Prf.allE (valArgmin f m x) hall
  exact valLT_congr (valEq_refl v) (valEq_symm (valMinOver_eq_valArgmin f x hm)) (hinst.impE hj)

theorem valMinOver_isFin_of_mem (f : PTm 2) {i m : PTm n} (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hfin : Γ ⊢[PRAAx] valIsFin (inst2 f i x)) :
    Γ ⊢[PRAAx] valIsFin (valMinOver f m x) :=
  valIsFin_of_valLE_fin (valMinOver_le f x hi) hfin

theorem valMinOver_mono {f g : PTm 2} {m x y : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] valLE (valMinOver f m x) (valMinOver g m y) := by
  refine valMinOver_ge g y ?_
  ipra_enter [hi] using [subst_valLE, subst_valMinOver, subst_inst2, gvs_subst_up_shift]
  exact valLE_trans (valMinOver_le f (Syn.shift x) hi) (h.allOpen.wk.impE hi)

theorem valMinOver_congr {f g : PTm 2} {m x y : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valEq (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] valEq (valMinOver f m x) (valMinOver g m y) := by
  refine .andI (valMinOver_mono ?_) (valMinOver_mono ?_)
  · ipra_enter [hi] using [subst_valLE, subst_inst2, gvs_subst_up_shift]
    exact (h.allOpen.wk.impE hi).andE₁
  · ipra_enter [hi] using [subst_valLE, subst_inst2, gvs_subst_up_shift]
    exact (h.allOpen.wk.impE hi).andE₂

theorem valMinOver_add_left (f g : PTm 2) {m : PTm n} (x y c : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valEq (inst2 g (var 0) (Syn.shift y))
        (valAdd (Syn.shift c) (inst2 f (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] valEq (valMinOver g m y) (valAdd c (valMinOver f m x)) := by
  refine .andI ?_ ?_
  · have hm_lt := valArgmin_lt f x hm
    have hinst : Γ ⊢[PRAAx] lt (valArgmin f m x) m ⟶
        valEq (inst2 g (valArgmin f m x) y) (valAdd c (inst2 f (valArgmin f m x) x)) := by
      simpa only [Fm.subst_imp, subst_lt, subst_valEq, subst_valAdd, subst_inst2,
        Syn.subst_var, Syn.inst_zero, gvs_subst_inst_shift, Syn.shift] using Prf.allE (valArgmin f m x) h
    have heq := valEq_trans (hinst.impE hm_lt)
      (valAdd_congr (valEq_refl c) (valEq_symm (valMinOver_eq_valArgmin f x hm)))
    exact valLE_congr (valEq_refl _) heq (valMinOver_le g y hm_lt)
  · refine valMinOver_ge g y ?_
    ipra_enter [hi] using [subst_valLE, subst_valAdd, subst_valMinOver, subst_inst2, gvs_subst_up_shift]
    have hmono := valAdd_mono (valLE_refl (Syn.shift c)) (valMinOver_le f (Syn.shift x) hi)
    exact valLE_congr (valEq_refl _) (valEq_symm (h.allOpen.wk.impE hi)) hmono

private def valArgminLastStep (g : PTm 2) : PTm 3 :=
  valIte (valLEBool (inst2 g (var 0) (var 2)) (inst2 g (var 1) (var 2))) (var 0) (var 1)

/-- Largest index `i < m` minimizing `g(i, y)` (returning `0` when `m = 0`). -/
def valArgminLast (g : PTm 2) (m y : PTm n) : PTm n :=
  ap2 (rec2 zero (valArgminLastStep g)) m y

@[simp] theorem subst_valArgminLast {m : ℕ} (σ : Fin n → PTm m) (g : PTm 2) (k y : PTm n) :
    Syn.subst σ (valArgminLast g k y) = valArgminLast g (Syn.subst σ k) (Syn.subst σ y) := by
  simp [valArgminLast, subst_ap2]

private theorem congrValArgminLast (g : PTm 2) {k k' y y' : PTm n}
    (hk : Γ ⊢[PRAAx] k ≐ k') (hy : Γ ⊢[PRAAx] y ≐ y') :
    Γ ⊢[PRAAx] valArgminLast g k y ≐ valArgminLast g k' y' := by
  ipra_congr (valArgminLast g (var 0) (var 1) : PTm 2) with [hk, hy]

theorem valArgminLast_zero (g : PTm 2) (y : PTm n) :
    Γ ⊢[PRAAx] valArgminLast g zero y ≐ zero := by
  simpa [valArgminLast, PTm.subst_zero] using rec2_zero (Γ := Γ) zero (valArgminLastStep g) y

theorem valArgminLast_succ (g : PTm 2) (k y : PTm n) :
    Γ ⊢[PRAAx] valArgminLast g (succ k) y ≐
      valIte (valLEBool (inst2 g k y) (inst2 g (valArgminLast g k y) y)) k (valArgminLast g k y) := by
  have h := rec2_succ (Γ := Γ) zero (valArgminLastStep g) k y
  simp only [valArgminLastStep, subst_valIte, subst_valLEBool, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h

theorem valArgminLast_lt (g : PTm 2) {m : PTm n} (y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lt (valArgminLast g m y) m := by
  have himp : Γ ⊢[PRAAx] le one m ⟶ lt (valArgminLast g m y) m := by
    ipra_induct m using [subst_le, subst_lt, subst_valArgminLast]
    · ipra_enter [hm0] using [subst_le, subst_lt, subst_valArgminLast]
      exact .botE _ (lt_irrefl zero Fm.bot hm0)
    · ipra_step [ih] using [subst_le, subst_lt, subst_valArgminLast]
      ipra_scope k sh Δ shifting [y]
      ipra_enter [hm'] with [ih] using [subst_le, subst_lt, subst_valArgminLast, gvs_subst_up_shift]
      ipra_cases (zero_or_succ k) as [hk0, hks] with [ih]
      · have harg0 := (congrValArgminLast g hk0 (.eqRefl y')).eqTrans (valArgminLast_zero g y')
        have hlt_prev := lt_congr harg0.eqSymm (congrSucc hk0).eqSymm (gvs_lt_succ_self (zero : PTm _))
        ipra_cases (valLEBool_zero_or_one (inst2 g k y') (inst2 g (valArgminLast g k y') y'))
            as [hb0, hb1] with [hlt_prev]
        · have he := (valArgminLast_succ g k y').eqTrans (valIte_zero k (valArgminLast g k y') hb0)
          exact lt_congr he.eqSymm (.eqRefl (succ k)) (gvs_lt_succ_self k)
        · have he := (valArgminLast_succ g k y').eqTrans
            (valIte_pos k (valArgminLast g k y') (le_congr (.eqRefl one) hb1.eqSymm (le_refl one)))
          exact lt_congr he.eqSymm (.eqRefl (succ k)) hlt_prev
      · have hk1 := Order.zero_lt_of_eq_succ hks
        have hlt_prev := gvs_lt_trans (ih.impE hk1) (gvs_lt_succ_self k)
        ipra_cases (valLEBool_zero_or_one (inst2 g k y') (inst2 g (valArgminLast g k y') y'))
            as [hb0, hb1] with [hlt_prev]
        · have he := (valArgminLast_succ g k y').eqTrans (valIte_zero k (valArgminLast g k y') hb0)
          exact lt_congr he.eqSymm (.eqRefl (succ k)) (gvs_lt_succ_self k)
        · have he := (valArgminLast_succ g k y').eqTrans
            (valIte_pos k (valArgminLast g k y') (le_congr (.eqRefl one) hb1.eqSymm (le_refl one)))
          exact lt_congr he.eqSymm (.eqRefl (succ k)) hlt_prev
  exact himp.impE hm

theorem valArgminLast_le (g : PTm 2) {i m : PTm n} (y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] valLE (inst2 g (valArgminLast g m y) y) (inst2 g i y) := by
  have himp : Γ ⊢[PRAAx] lt i m ⟶ valLE (inst2 g (valArgminLast g m y) y) (inst2 g i y) := by
    ipra_induct m using [subst_lt, subst_valLE, subst_inst2, subst_valArgminLast]
    · ipra_enter [hi0] using [subst_lt, subst_valLE, subst_inst2, subst_valArgminLast]
      exact lt_zero_absurd _ hi0
    · ipra_step [ih] using [subst_lt, subst_valLE, subst_inst2, subst_valArgminLast]
      ipra_scope k sh Δ shifting [i, y]
      ipra_enter [hi'] with [ih] using [subst_lt, subst_valLE, subst_inst2, subst_valArgminLast,
        gvs_subst_up_shift]
      ipra_cases (valLE_or_valLT (inst2 g k y') (inst2 g (valArgminLast g k y') y'))
          as [hcur, hprev] with [ih, hi']
      · have he := (valArgminLast_succ g k y').eqTrans
          (valIte_zero k (valArgminLast g k y') (valLEBool_zero_of_le hcur))
        have hval_eq := congrInst2 g he (.eqRefl y')
        ipra_cases (Order.lt_succ_cases hi') as [hilt, hieq] with [ih, hcur, hval_eq]
        · have hsub := valLE_trans hcur (ih.impE hilt)
          exact valLE_congr (valEq_symm (valEq_of_eq hval_eq)) (valEq_refl _) hsub
        · have hieq_v := congrInst2 g hieq.eqSymm (.eqRefl y')
          exact valLE_congr (valEq_symm (valEq_of_eq hval_eq)) (valEq_of_eq hieq_v) (valLE_refl _)
      · have he := (valArgminLast_succ g k y').eqTrans
          (valIte_pos k (valArgminLast g k y')
            (le_congr (.eqRefl one) (valLEBool_one_of_lt hprev).eqSymm (le_refl one)))
        have hval_eq := congrInst2 g he (.eqRefl y')
        ipra_cases (Order.lt_succ_cases hi') as [hilt, hieq] with [ih, hprev, hval_eq]
        · exact valLE_congr (valEq_symm (valEq_of_eq hval_eq)) (valEq_refl _) (ih.impE hilt)
        · have hieq_v := congrInst2 g hieq.eqSymm (.eqRefl y')
          exact valLE_congr (valEq_symm (valEq_of_eq hval_eq)) (valEq_of_eq hieq_v)
            (valLE_of_valLT hprev)
  exact himp.impE hi

theorem valArgminLast_strict_after (g : PTm 2) {i m : PTm n} (y : PTm n)
    (hgt : Γ ⊢[PRAAx] lt (valArgminLast g m y) i) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] valLT (inst2 g (valArgminLast g m y) y) (inst2 g i y) := by
  have himp : Γ ⊢[PRAAx] (lt (valArgminLast g m y) i ⋏ lt i m) ⟶
      valLT (inst2 g (valArgminLast g m y) y) (inst2 g i y) := by
    ipra_induct m using [subst_lt, subst_valLT, subst_inst2, subst_valArgminLast]
    · ipra_enter [hb] using [subst_lt, subst_valLT, subst_inst2, subst_valArgminLast]
      exact lt_zero_absurd _ hb.andE₂
    · ipra_step [ih] using [subst_lt, subst_valLT, subst_inst2, subst_valArgminLast]
      ipra_scope k sh Δ shifting [i, y]
      ipra_enter [hb] with [ih] using [subst_lt, subst_valLT, subst_inst2, subst_valArgminLast,
        gvs_subst_up_shift]
      have hgt' := hb.andE₁
      have hi' := hb.andE₂
      have hle_k := Order.le_of_lt_succ hi'
      ipra_cases (valLE_or_valLT (inst2 g k y') (inst2 g (valArgminLast g k y') y'))
          as [hcur, hprev] with [ih, hgt', hle_k]
      · have he := (valArgminLast_succ g k y').eqTrans
          (valIte_zero k (valArgminLast g k y') (valLEBool_zero_of_le hcur))
        exact lt_irrefl k _ (lt_of_lt_of_le (lt_congr he (.eqRefl i') hgt') hle_k)
      · have he := (valArgminLast_succ g k y').eqTrans
          (valIte_pos k (valArgminLast g k y')
            (le_congr (.eqRefl one) (valLEBool_one_of_lt hprev).eqSymm (le_refl one)))
        have hval_eq := congrInst2 g he (.eqRefl y')
        have hgt_prev := lt_congr he (.eqRefl i') hgt'
        ipra_cases (lt_or_eq_of_le hle_k) as [hilt, hieq] with [ih, hprev, hval_eq, hgt_prev]
        · exact valLT_congr (valEq_symm (valEq_of_eq hval_eq)) (valEq_refl _)
            (ih.impE (.andI hgt_prev hilt))
        · have hieq_v := congrInst2 g hieq.eqSymm (.eqRefl y')
          exact valLT_congr (valEq_symm (valEq_of_eq hval_eq)) (valEq_of_eq hieq_v) hprev
  exact himp.impE (.andI hgt hi)

theorem valArgmin_le_valArgminLast (g : PTm 2) (m y : PTm n) :
    Γ ⊢[PRAAx] le (valArgmin g m y) (valArgminLast g m y) := by
  ipra_cases (zero_or_succ m) as [hm0, hms]
  · have h1 : ((m ≐ zero) :: Γ) ⊢[PRAAx] valArgmin g m y ≐ zero := by
      have he : ((m ≐ zero) :: Γ) ⊢[PRAAx] valArgmin g m y ≐ valArgmin g zero y := by
        ipra_congr (valArgmin g (var 0) (var 1) : PTm 2) with [hm0, .eqRefl y]
      exact he.eqTrans (valArgmin_zero g y)
    have h2 : ((m ≐ zero) :: Γ) ⊢[PRAAx] valArgminLast g m y ≐ zero := by
      have he : ((m ≐ zero) :: Γ) ⊢[PRAAx] valArgminLast g m y ≐ valArgminLast g zero y := by
        ipra_congr (valArgminLast g (var 0) (var 1) : PTm 2) with [hm0, .eqRefl y]
      exact he.eqTrans (valArgminLast_zero g y)
    exact le_congr h1.eqSymm h2.eqSymm (le_refl zero)
  · have hm : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] le one m := Order.zero_lt_of_eq_succ hms
    ipra_cases (gvs_le_or_lt (valArgmin g m y) (valArgminLast g m y)) as [hle, hlt] with [hm]
    · exact hle
    · have hmin_lt := valArgmin_strict_before g y hlt
      have hmax_le := valArgminLast_le g y (valArgmin_lt g y hm)
      exact .botE _ (valLE_and_valLT_absurd hmax_le hmin_lt)

theorem valMinOver_eq_valArgminLast (g : PTm 2) {m : PTm n} (y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] valEq (valMinOver g m y) (inst2 g (valArgminLast g m y) y) := by
  refine .andI (valMinOver_le g y (valArgminLast_lt g y hm)) ?_
  refine valMinOver_ge g y ?_
  ipra_enter [hi] using [subst_valLE, subst_inst2, subst_valArgminLast, gvs_subst_up_shift]
  exact valArgminLast_le g (Syn.shift y) hi

/-! ## Section 1: Constructive Gauss Valuation, Extremal Indices & Segment Length -/

/-- Weighted valuation term `f(i, x) + i * (sNum / sDen)` at rational slope `sNum / sDen`. -/
def gaussWeight (f : PTm 2) (i x sNum sDen : PTm n) : PTm n :=
  valAdd (inst2 f i x) (valFin (i * sNum) sDen)

/-- Closed `PTm 2` body packaging `(i, ⟨x, ⟨sNum, sDen⟩⟩)` for `valMinOver` / `valArgmin`. -/
def gaussWeightBody (f : PTm 2) : PTm 2 :=
  gaussWeight f (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- Smallest index `i < m` achieving the Gauss minimum at slope `sNum / sDen`. -/
def gaussMinIdx (f : PTm 2) (m x sNum sDen : PTm n) : PTm n :=
  valArgmin (gaussWeightBody f) m (pairT x (pairT sNum sDen))

/-- Largest index `i < m` achieving the Gauss minimum at slope `sNum / sDen`. -/
def gaussMaxIdx (f : PTm 2) (m x sNum sDen : PTm n) : PTm n :=
  valArgminLast (gaussWeightBody f) m (pairT x (pairT sNum sDen))

/-- Constructive Gauss valuation `min_{i < m} (f(i, x) + i * (sNum / sDen))`. -/
def gaussVal (f : PTm 2) (m x sNum sDen : PTm n) : PTm n :=
  valMinOver (gaussWeightBody f) m (pairT x (pairT sNum sDen))

/-- Horizontal length `gaussMaxIdx ∸ gaussMinIdx` of the minimizing Newton segment. -/
def gaussSegLen (f : PTm 2) (m x sNum sDen : PTm n) : PTm n :=
  monus (gaussMaxIdx f m x sNum sDen) (gaussMinIdx f m x sNum sDen)

@[simp] theorem subst_gaussWeight {m : ℕ} (σ : Fin n → PTm m)
    (f : PTm 2) (i x sNum sDen : PTm n) :
    Syn.subst σ (gaussWeight f i x sNum sDen) =
      gaussWeight f (Syn.subst σ i) (Syn.subst σ x) (Syn.subst σ sNum) (Syn.subst σ sDen) := by
  simp only [gaussWeight, subst_valAdd, subst_inst2, subst_valFin, PTm.subst_mul]

@[simp] theorem subst_gaussMinIdx {m : ℕ} (σ : Fin n → PTm m)
    (f : PTm 2) (k x sNum sDen : PTm n) :
    Syn.subst σ (gaussMinIdx f k x sNum sDen) =
      gaussMinIdx f (Syn.subst σ k) (Syn.subst σ x) (Syn.subst σ sNum) (Syn.subst σ sDen) := by
  simp only [gaussMinIdx, subst_valArgmin, subst_pairT]

@[simp] theorem subst_gaussMaxIdx {m : ℕ} (σ : Fin n → PTm m)
    (f : PTm 2) (k x sNum sDen : PTm n) :
    Syn.subst σ (gaussMaxIdx f k x sNum sDen) =
      gaussMaxIdx f (Syn.subst σ k) (Syn.subst σ x) (Syn.subst σ sNum) (Syn.subst σ sDen) := by
  simp only [gaussMaxIdx, subst_valArgminLast, subst_pairT]

@[simp] theorem subst_gaussVal {m : ℕ} (σ : Fin n → PTm m)
    (f : PTm 2) (k x sNum sDen : PTm n) :
    Syn.subst σ (gaussVal f k x sNum sDen) =
      gaussVal f (Syn.subst σ k) (Syn.subst σ x) (Syn.subst σ sNum) (Syn.subst σ sDen) := by
  simp only [gaussVal, subst_valMinOver, subst_pairT]

@[simp] theorem subst_gaussSegLen {m : ℕ} (σ : Fin n → PTm m)
    (f : PTm 2) (k x sNum sDen : PTm n) :
    Syn.subst σ (gaussSegLen f k x sNum sDen) =
      gaussSegLen f (Syn.subst σ k) (Syn.subst σ x) (Syn.subst σ sNum) (Syn.subst σ sDen) := by
  simp only [gaussSegLen, PTm.subst_monus, subst_gaussMaxIdx, subst_gaussMinIdx]

theorem gaussWeightBody_eval (f : PTm 2) (i x sNum sDen : PTm n) :
    Γ ⊢[PRAAx] inst2 (gaussWeightBody f) i (pairT x (pairT sNum sDen)) ≐
      gaussWeight f i x sNum sDen := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT x (pairT sNum sDen)] (gaussWeightBody f) ≐
    gaussWeight f i x sNum sDen
  rw [gaussWeightBody]
  simp only [subst_gaussWeight, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    subst_fstT, subst_sndT]
  have hx : Γ ⊢[PRAAx] fstT (pairT x (pairT sNum sDen)) ≐ x := fst_pair _ _
  have hs : Γ ⊢[PRAAx] sndT (pairT x (pairT sNum sDen)) ≐ pairT sNum sDen := snd_pair _ _
  have hsn : Γ ⊢[PRAAx] fstT (sndT (pairT x (pairT sNum sDen))) ≐ sNum :=
    (congrFst hs).eqTrans (fst_pair _ _)
  have hsd : Γ ⊢[PRAAx] sndT (sndT (pairT x (pairT sNum sDen))) ≐ sDen :=
    (congrSnd hs).eqTrans (snd_pair _ _)
  ipra_congr (gaussWeight f (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl i, hx, hsn, hsd]

theorem gaussWeight_congr (f : PTm 2) {i i' x x' sNum sNum' sDen sDen' : PTm n}
    (hi : Γ ⊢[PRAAx] i ≐ i') (hx : Γ ⊢[PRAAx] x ≐ x')
    (hn : Γ ⊢[PRAAx] sNum ≐ sNum') (hd : Γ ⊢[PRAAx] sDen ≐ sDen') :
    Γ ⊢[PRAAx] gaussWeight f i x sNum sDen ≐ gaussWeight f i' x' sNum' sDen' := by
  ipra_congr (gaussWeight f (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hi, hx, hn, hd]

theorem gaussMinIdx_lt (f : PTm 2) {m : PTm n} (x sNum sDen : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lt (gaussMinIdx f m x sNum sDen) m :=
  valArgmin_lt (gaussWeightBody f) (pairT x (pairT sNum sDen)) hm

theorem gaussMaxIdx_lt (f : PTm 2) {m : PTm n} (x sNum sDen : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lt (gaussMaxIdx f m x sNum sDen) m :=
  valArgminLast_lt (gaussWeightBody f) (pairT x (pairT sNum sDen)) hm

theorem gaussVal_le_weight (f : PTm 2) {i m : PTm n} (x sNum sDen : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] valLE (gaussVal f m x sNum sDen) (gaussWeight f i x sNum sDen) :=
  valLE_congr (valEq_refl _) (valEq_of_eq (gaussWeightBody_eval f i x sNum sDen))
    (valMinOver_le (gaussWeightBody f) (pairT x (pairT sNum sDen)) hi)

theorem gaussVal_ge (f : PTm 2) {m v : PTm n} (x sNum sDen : PTm n)
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (Syn.shift v) (gaussWeight f (var 0) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen)))) :
    Γ ⊢[PRAAx] valLE v (gaussVal f m x sNum sDen) := by
  refine valMinOver_ge (gaussWeightBody f) (pairT x (pairT sNum sDen)) ?_
  ipra_enter [hi] using [subst_valLE, subst_inst2, subst_pairT, gvs_subst_up_shift]
  exact valLE_congr (valEq_refl _)
    (valEq_symm (valEq_of_eq (gaussWeightBody_eval f (var 0) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))))
    (hall.allOpen.wk.impE hi)

theorem gaussVal_eq_minIdx (f : PTm 2) {m : PTm n} (x sNum sDen : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] valEq (gaussVal f m x sNum sDen)
      (gaussWeight f (gaussMinIdx f m x sNum sDen) x sNum sDen) :=
  valEq_trans (valMinOver_eq_valArgmin (gaussWeightBody f) (pairT x (pairT sNum sDen)) hm)
    (valEq_of_eq (gaussWeightBody_eval f (gaussMinIdx f m x sNum sDen) x sNum sDen))

theorem gaussVal_eq_maxIdx (f : PTm 2) {m : PTm n} (x sNum sDen : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] valEq (gaussVal f m x sNum sDen)
      (gaussWeight f (gaussMaxIdx f m x sNum sDen) x sNum sDen) :=
  valEq_trans (valMinOver_eq_valArgminLast (gaussWeightBody f) (pairT x (pairT sNum sDen)) hm)
    (valEq_of_eq (gaussWeightBody_eval f (gaussMaxIdx f m x sNum sDen) x sNum sDen))

theorem gaussVal_isFin_of_mem (f : PTm 2) {i m : PTm n} (x sNum sDen : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hfin : Γ ⊢[PRAAx] valIsFin (inst2 f i x)) :
    Γ ⊢[PRAAx] valIsFin (gaussVal f m x sNum sDen) :=
  valIsFin_of_valLE_fin (gaussVal_le_weight f x sNum sDen hi)
    (valAdd_isFin hfin (valFin_isFin _ _))

theorem gaussVal_one_le_of_isFin (f : PTm 2) {m : PTm n} (x sNum sDen : PTm n)
    (hfin : Γ ⊢[PRAAx] valIsFin (gaussVal f m x sNum sDen)) :
    Γ ⊢[PRAAx] le one m := by
  ipra_cases (zero_or_succ m) as [hm0, hms] with [hfin]
  · have hinf : ((m ≐ zero) :: Γ) ⊢[PRAAx] gaussVal f m x sNum sDen ≐ valInf := by
      have he : ((m ≐ zero) :: Γ) ⊢[PRAAx] gaussVal f m x sNum sDen ≐ gaussVal f zero x sNum sDen := by
        ipra_congr (gaussVal f (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hm0, .eqRefl x, .eqRefl sNum, .eqRefl sDen]
      exact he.eqTrans (valMinOver_zero (gaussWeightBody f) (pairT x (pairT sNum sDen)))
    exact .botE _ (valIsFin_and_valIsInf_absurd hfin (gvs_valIsInf_of_eq_inf hinf))
  · exact Order.zero_lt_of_eq_succ hms

theorem gaussMinIdx_isFin_of_val_isFin (f : PTm 2) {m : PTm n} (x sNum sDen : PTm n)
    (hfin : Γ ⊢[PRAAx] valIsFin (gaussVal f m x sNum sDen)) :
    Γ ⊢[PRAAx] valIsFin (inst2 f (gaussMinIdx f m x sNum sDen) x) := by
  have hm := gaussVal_one_le_of_isFin f x sNum sDen hfin
  have hw_fin := valIsFin_of_valLE_fin (gaussVal_eq_minIdx f x sNum sDen hm).andE₂ hfin
  exact valIsFin_of_valLE_fin (valAdd_le_left _ _) hw_fin

theorem gaussMaxIdx_isFin_of_val_isFin (f : PTm 2) {m : PTm n} (x sNum sDen : PTm n)
    (hfin : Γ ⊢[PRAAx] valIsFin (gaussVal f m x sNum sDen)) :
    Γ ⊢[PRAAx] valIsFin (inst2 f (gaussMaxIdx f m x sNum sDen) x) := by
  have hm := gaussVal_one_le_of_isFin f x sNum sDen hfin
  have hw_fin := valIsFin_of_valLE_fin (gaussVal_eq_maxIdx f x sNum sDen hm).andE₂ hfin
  exact valIsFin_of_valLE_fin (valAdd_le_left _ _) hw_fin

theorem gaussMinIdx_le_gaussMaxIdx (f : PTm 2) (m x sNum sDen : PTm n) :
    Γ ⊢[PRAAx] le (gaussMinIdx f m x sNum sDen) (gaussMaxIdx f m x sNum sDen) :=
  valArgmin_le_valArgminLast (gaussWeightBody f) m (pairT x (pairT sNum sDen))

theorem gaussMinIdx_strict_before (f : PTm 2) {i m : PTm n} (x sNum sDen : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (gaussMinIdx f m x sNum sDen)) :
    Γ ⊢[PRAAx] valLT (gaussVal f m x sNum sDen) (gaussWeight f i x sNum sDen) := by
  have hm : Γ ⊢[PRAAx] le one m := by
    ipra_cases (zero_or_succ m) as [hm0, hms] with [hi]
    · have harg0 : ((m ≐ zero) :: Γ) ⊢[PRAAx] gaussMinIdx f m x sNum sDen ≐ zero := by
        have he : ((m ≐ zero) :: Γ) ⊢[PRAAx] gaussMinIdx f m x sNum sDen ≐ gaussMinIdx f zero x sNum sDen := by
          ipra_congr (gaussMinIdx f (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hm0, .eqRefl x, .eqRefl sNum, .eqRefl sDen]
        exact he.eqTrans (valArgmin_zero (gaussWeightBody f) (pairT x (pairT sNum sDen)))
      exact lt_zero_absurd _ (lt_congr (.eqRefl i) harg0 hi)
    · exact Order.zero_lt_of_eq_succ hms
  have hlt := valArgmin_strict_before (gaussWeightBody f) (pairT x (pairT sNum sDen)) hi
  exact valLT_congr (valEq_symm (valMinOver_eq_valArgmin (gaussWeightBody f) (pairT x (pairT sNum sDen)) hm))
    (valEq_of_eq (gaussWeightBody_eval f i x sNum sDen)) hlt

theorem gaussMaxIdx_strict_after (f : PTm 2) {i m : PTm n} (x sNum sDen : PTm n)
    (hgt : Γ ⊢[PRAAx] lt (gaussMaxIdx f m x sNum sDen) i)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] valLT (gaussVal f m x sNum sDen) (gaussWeight f i x sNum sDen) := by
  have hm : Γ ⊢[PRAAx] le one m := lt_of_le_of_lt (zero_le i) hi
  have hlt := valArgminLast_strict_after (gaussWeightBody f) (pairT x (pairT sNum sDen)) hgt hi
  exact valLT_congr (valEq_symm (valMinOver_eq_valArgminLast (gaussWeightBody f) (pairT x (pairT sNum sDen)) hm))
    (valEq_of_eq (gaussWeightBody_eval f i x sNum sDen)) hlt

theorem gaussMinIdx_unique (f : PTm 2) {j m : PTm n} (x sNum sDen : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m)
    (hmin : Γ ⊢[PRAAx] valLE (gaussWeight f j x sNum sDen) (gaussVal f m x sNum sDen))
    (hstrict : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift j) ⟶
      valLT (gaussWeight f (Syn.shift j) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
        (gaussWeight f (var 0) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen)))) :
    Γ ⊢[PRAAx] gaussMinIdx f m x sNum sDen ≐ j := by
  have hm : Γ ⊢[PRAAx] le one m := lt_of_le_of_lt (zero_le j) hj
  ipra_cases (lt_or_le (gaussMinIdx f m x sNum sDen) j) as [hlt, hle] with [hj, hmin, hstrict, hm]
  · have hinst : ((lt (gaussMinIdx f m x sNum sDen) j) :: Γ) ⊢[PRAAx]
        lt (gaussMinIdx f m x sNum sDen) j ⟶
        valLT (gaussWeight f j x sNum sDen) (gaussWeight f (gaussMinIdx f m x sNum sDen) x sNum sDen) := by
      simpa only [Fm.subst_imp, subst_lt, subst_valLT, subst_gaussWeight,
        Syn.subst_var, Syn.inst_zero, gvs_subst_inst_shift, Syn.shift] using Prf.allE (gaussMinIdx f m x sNum sDen) hstrict
    have hw_lt := hinst.impE Prf.hyp0
    have hbot := valLT_congr (valEq_refl _) (valEq_symm (gaussVal_eq_minIdx f x sNum sDen hm)) hw_lt
    exact .botE _ (valLE_and_valLT_absurd (gaussVal_le_weight f x sNum sDen hj) hbot)
  · ipra_cases (lt_or_eq_of_le hle) as [hgt, heq] with [hmin, hm]
    · have hbot := gaussMinIdx_strict_before f x sNum sDen hgt
      exact .botE _ (valLE_and_valLT_absurd hmin hbot)
    · exact heq.eqSymm

theorem gaussMaxIdx_unique (f : PTm 2) {j m : PTm n} (x sNum sDen : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m)
    (hmin : Γ ⊢[PRAAx] valLE (gaussWeight f j x sNum sDen) (gaussVal f m x sNum sDen))
    (hstrict : Γ ⊢[PRAAx] Fm.all (lt (Syn.shift j) (var 0) ⟶ lt (var 0) (Syn.shift m) ⟶
      valLT (gaussWeight f (Syn.shift j) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
        (gaussWeight f (var 0) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen)))) :
    Γ ⊢[PRAAx] gaussMaxIdx f m x sNum sDen ≐ j := by
  have hm : Γ ⊢[PRAAx] le one m := lt_of_le_of_lt (zero_le j) hj
  have hk_lt := gaussMaxIdx_lt f x sNum sDen hm
  ipra_cases (lt_or_le j (gaussMaxIdx f m x sNum sDen)) as [hgt, hle] with [hj, hmin, hstrict, hk_lt, hm]
  · have hinst : ((lt j (gaussMaxIdx f m x sNum sDen)) :: Γ) ⊢[PRAAx]
        lt j (gaussMaxIdx f m x sNum sDen) ⟶ lt (gaussMaxIdx f m x sNum sDen) m ⟶
        valLT (gaussWeight f j x sNum sDen) (gaussWeight f (gaussMaxIdx f m x sNum sDen) x sNum sDen) := by
      simpa only [Fm.subst_imp, subst_lt, subst_valLT, subst_gaussWeight,
        Syn.subst_var, Syn.inst_zero, gvs_subst_inst_shift, Syn.shift] using Prf.allE (gaussMaxIdx f m x sNum sDen) hstrict
    have hw_lt := (hinst.impE Prf.hyp0).impE hk_lt
    have hbot := valLT_congr (valEq_refl _) (valEq_symm (gaussVal_eq_maxIdx f x sNum sDen hm)) hw_lt
    exact .botE _ (valLE_and_valLT_absurd (gaussVal_le_weight f x sNum sDen hj) hbot)
  · ipra_cases (lt_or_eq_of_le hle) as [hlt, heq] with [hj, hmin]
    · have hbot := gaussMaxIdx_strict_after f x sNum sDen hlt hj
      exact .botE _ (valLE_and_valLT_absurd hmin hbot)
    · exact heq

theorem gaussVal_unique_min_eq (f : PTm 2) {j m : PTm n} (x sNum sDen : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m)
    (hstrict : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      valLT (gaussWeight f (Syn.shift j) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
        (gaussWeight f (var 0) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen)))) :
    Γ ⊢[PRAAx] valEq (gaussVal f m x sNum sDen) (gaussWeight f j x sNum sDen) ⋏
      ((gaussMinIdx f m x sNum sDen ≐ j) ⋏
       ((gaussMaxIdx f m x sNum sDen ≐ j) ⋏ (gaussSegLen f m x sNum sDen ≐ zero))) := by
  have hge : Γ ⊢[PRAAx] valLE (gaussWeight f j x sNum sDen) (gaussVal f m x sNum sDen) := by
    refine gaussVal_ge f x sNum sDen ?_
    ipra_enter [hi] using [subst_valLE, subst_gaussWeight, gvs_subst_up_shift]
    ipra_cases (eq_or_ne (var 0) (Syn.shift j)) as [heq, hne] with [hi]
    · exact gvs_valLE_of_eq (gaussWeight_congr f heq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _))
    · exact valLE_of_valLT ((hstrict.allOpen.wk.wk.impE hi).impE hne)
  have hval := valEq_symm (.andI hge (gaussVal_le_weight f x sNum sDen hj))
  have hmin : Γ ⊢[PRAAx] gaussMinIdx f m x sNum sDen ≐ j := by
    refine gaussMinIdx_unique f x sNum sDen hj hge ?_
    ipra_enter [hi] with [hj] using [subst_valLT, subst_gaussWeight, gvs_subst_up_shift, gvs_subst_up_shift']
    have hlt_m := gvs_lt_trans hi hj
    refine (hstrict.allOpen.wk.impE hlt_m).impE (.impI (gvs_with_hyp0 fun hveq =>
      lt_irrefl (var 0) _ (lt_congr (.eqRefl (var 0)) (Prf.eqSymm hveq) hi.wk)))
  have hmax : Γ ⊢[PRAAx] gaussMaxIdx f m x sNum sDen ≐ j := by
    refine gaussMaxIdx_unique f x sNum sDen hj hge ?_
    ipra_enter [hgt] using [subst_valLT, subst_gaussWeight, gvs_subst_up_shift, gvs_subst_up_shift']
    refine .impI ?_
    refine gvs_with_hyp0 fun hlt_m => ?_
    refine (hstrict.allOpen.wk.wk.impE hlt_m).impE (.impI (gvs_with_hyp0 fun hveq =>
      lt_irrefl (var 0) _ (lt_congr (Prf.eqSymm hveq) (.eqRefl (var 0)) hgt.wk.wk)))
  have hlen : Γ ⊢[PRAAx] gaussSegLen f m x sNum sDen ≐ zero :=
    (congrMonus hmax hmin).eqTrans (monus_self j)
  exact .andI hval (.andI hmin (.andI hmax hlen))

theorem gaussSegLen_eq_zero_iff (f : PTm 2) (m x sNum sDen : PTm n) :
    Γ ⊢[PRAAx] (gaussSegLen f m x sNum sDen ≐ zero ⟶
      gaussMinIdx f m x sNum sDen ≐ gaussMaxIdx f m x sNum sDen) ⋏
      (gaussMinIdx f m x sNum sDen ≐ gaussMaxIdx f m x sNum sDen ⟶
      gaussSegLen f m x sNum sDen ≐ zero) := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact le_antisymm (gaussMinIdx_le_gaussMaxIdx f m x sNum sDen).wk Prf.hyp0
  · exact (congrMonus Prf.hyp0.eqSymm (.eqRefl _)).eqTrans (monus_self _)

/-! ## Section 2: Slope Geometry, Monotonicity & Supporting Line Concavity -/

theorem gaussWeight_mono_slope (f : PTm 2) (i x sNum₁ sDen₁ sNum₂ sDen₂ : PTm n)
    (hd₁ : Γ ⊢[PRAAx] le one sDen₁) (hd₂ : Γ ⊢[PRAAx] le one sDen₂)
    (hs : Γ ⊢[PRAAx] le (sNum₁ * sDen₂) (sNum₂ * sDen₁)) :
    Γ ⊢[PRAAx] valLE (gaussWeight f i x sNum₁ sDen₁) (gaussWeight f i x sNum₂ sDen₂) := by
  have hslope : Γ ⊢[PRAAx] valLE (valFin (i * sNum₁) sDen₁) (valFin (i * sNum₂) sDen₂) := by
    refine valLE_valFin (i * sNum₁) sDen₁ (i * sNum₂) sDen₂ hd₁ hd₂ ?_
    have hmul := mul_le_mul_left i hs
    have hl : Γ ⊢[PRAAx] (i * sNum₁) * sDen₂ ≐ i * (sNum₁ * sDen₂) := by ipra_ring
    have hr : Γ ⊢[PRAAx] (i * sNum₂) * sDen₁ ≐ i * (sNum₂ * sDen₁) := by ipra_ring
    exact le_congr hl.eqSymm hr.eqSymm hmul
  exact valAdd_mono (valLE_refl (inst2 f i x)) hslope

theorem gaussVal_mono_slope (f : PTm 2) (m x sNum₁ sDen₁ sNum₂ sDen₂ : PTm n)
    (hd₁ : Γ ⊢[PRAAx] le one sDen₁) (hd₂ : Γ ⊢[PRAAx] le one sDen₂)
    (hs : Γ ⊢[PRAAx] le (sNum₁ * sDen₂) (sNum₂ * sDen₁)) :
    Γ ⊢[PRAAx] valLE (gaussVal f m x sNum₁ sDen₁) (gaussVal f m x sNum₂ sDen₂) := by
  refine gaussVal_ge f x sNum₂ sDen₂ ?_
  ipra_enter [hi] with [hd₁, hd₂, hs] using [subst_valLE, subst_gaussWeight, gvs_subst_up_shift]
  exact valLE_trans (gaussVal_le_weight f (Syn.shift x) (Syn.shift sNum₁) (Syn.shift sDen₁) hi)
    (gaussWeight_mono_slope f (var 0) (Syn.shift x) (Syn.shift sNum₁) (Syn.shift sDen₁)
      (Syn.shift sNum₂) (Syn.shift sDen₂) hd₁ hd₂ hs)

theorem gaussVal_isFin_mono_slope (f : PTm 2) {m : PTm n} (x sNum₁ sDen₁ sNum₂ sDen₂ : PTm n)
    (hfin : Γ ⊢[PRAAx] valIsFin (gaussVal f m x sNum₁ sDen₁)) :
    Γ ⊢[PRAAx] valIsFin (gaussVal f m x sNum₂ sDen₂) := by
  have hm := gaussVal_one_le_of_isFin f x sNum₁ sDen₁ hfin
  exact gaussVal_isFin_of_mem f x sNum₂ sDen₂ (gaussMinIdx_lt f x sNum₁ sDen₁ hm)
    (gaussMinIdx_isFin_of_val_isFin f x sNum₁ sDen₁ hfin)

theorem gaussVal_strict_dom (f : PTm 2) {k m : PTm n} (x sNum sDen : PTm n)
    (hmin : Γ ⊢[PRAAx] lt (gaussMinIdx f m x sNum sDen) m)
    (hle : Γ ⊢[PRAAx] le (gaussMinIdx f m x sNum sDen) k)
    (hgt : Γ ⊢[PRAAx] lt (gaussMaxIdx f m x sNum sDen) k)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] valLT (gaussVal f m x sNum sDen) (gaussWeight f k x sNum sDen) := by
  have _ := hmin; have _ := hle
  exact gaussMaxIdx_strict_after f x sNum sDen hgt hk

theorem gaussMinIdx_strict_dom (f : PTm 2) {k m : PTm n} (x sNum sDen : PTm n)
    (hlt : Γ ⊢[PRAAx] valLT (gaussVal f m x sNum sDen) (gaussWeight f k x sNum sDen))
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] neg (gaussMinIdx f m x sNum sDen ≐ k) := by
  have hm : Γ ⊢[PRAAx] le one m := lt_of_le_of_lt (zero_le k) hk
  refine .impI ?_
  refine gvs_with_hyp0 fun he => ?_
  have heq := gaussWeight_congr f he (.eqRefl x) (.eqRefl sNum) (.eqRefl sDen)
  have hbot := valLT_congr (gaussVal_eq_minIdx f x sNum sDen hm).wk (valEq_of_eq heq.eqSymm) hlt.wk
  exact valLE_and_valLT_absurd (valLE_refl _) hbot

theorem gaussMaxIdx_strict_dom (f : PTm 2) {k m : PTm n} (x sNum sDen : PTm n)
    (hlt : Γ ⊢[PRAAx] valLT (gaussVal f m x sNum sDen) (gaussWeight f k x sNum sDen))
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] neg (gaussMaxIdx f m x sNum sDen ≐ k) := by
  have hm : Γ ⊢[PRAAx] le one m := lt_of_le_of_lt (zero_le k) hk
  refine .impI ?_
  refine gvs_with_hyp0 fun he => ?_
  have heq := gaussWeight_congr f he (.eqRefl x) (.eqRefl sNum) (.eqRefl sDen)
  have hbot := valLT_congr (gaussVal_eq_maxIdx f x sNum sDen hm).wk (valEq_of_eq heq.eqSymm) hlt.wk
  exact valLE_and_valLT_absurd (valLE_refl _) hbot

theorem gaussVal_shift_const (f g : PTm 2) {m : PTm n} (x y c sNum sDen : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valEq (inst2 g (var 0) (Syn.shift y))
        (valAdd (Syn.shift c) (inst2 f (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] valEq (gaussVal g m y sNum sDen) (valAdd c (gaussVal f m x sNum sDen)) := by
  refine valEq_trans (valMinOver_add_left (gaussWeightBody f) (gaussWeightBody g)
    (pairT x (pairT sNum sDen)) (pairT y (pairT sNum sDen)) c hm ?_) ?_
  · ipra_enter [hi] using [subst_valEq, subst_valAdd, subst_inst2, subst_pairT, gvs_subst_up_shift]
    have hinst := h.allOpen.wk.impE hi
    have hadd := valAdd_congr hinst (valEq_refl (valFin (var 0 * Syn.shift sNum) (Syn.shift sDen)))
    have hassoc := valEq_trans hadd (valAdd_assoc (Syn.shift c) (inst2 f (var 0) (Syn.shift x)) _)
    exact valEq_trans (valEq_of_eq (gaussWeightBody_eval g (var 0) (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen)))
      (valEq_trans hassoc (valAdd_congr (valEq_refl (Syn.shift c))
        (valEq_symm (valEq_of_eq (gaussWeightBody_eval f (var 0) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))))))
  · exact valEq_refl _

theorem gaussMinIdx_shift_const (f g : PTm 2) {m : PTm n} (x y c sNum sDen : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] valIsFin c)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valEq (inst2 g (var 0) (Syn.shift y))
        (valAdd (Syn.shift c) (inst2 f (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] gaussMinIdx g m y sNum sDen ≐ gaussMinIdx f m x sNum sDen := by
  have hshift := gaussVal_shift_const f g x y c sNum sDen hm h
  have hj_lt := gaussMinIdx_lt f x sNum sDen hm
  have hinst : Γ ⊢[PRAAx] lt (gaussMinIdx f m x sNum sDen) m ⟶
      valEq (inst2 g (gaussMinIdx f m x sNum sDen) y)
        (valAdd c (inst2 f (gaussMinIdx f m x sNum sDen) x)) := by
    simpa only [Fm.subst_imp, subst_lt, subst_valEq, subst_valAdd, subst_inst2,
      Syn.subst_var, Syn.inst_zero, gvs_subst_inst_shift, Syn.shift] using Prf.allE (gaussMinIdx f m x sNum sDen) h
  have heq1 := valAdd_congr (hinst.impE hj_lt) (valEq_refl (valFin (gaussMinIdx f m x sNum sDen * sNum) sDen))
  have heq2 : Γ ⊢[PRAAx] valEq (gaussWeight g (gaussMinIdx f m x sNum sDen) y sNum sDen)
      (valAdd c (gaussWeight f (gaussMinIdx f m x sNum sDen) x sNum sDen)) :=
    valEq_trans heq1 (valAdd_assoc c (inst2 f (gaussMinIdx f m x sNum sDen) x) _)
  have heq3 := valEq_trans heq2 (valAdd_congr (valEq_refl c) (valEq_symm (gaussVal_eq_minIdx f x sNum sDen hm)))
  refine gaussMinIdx_unique g y sNum sDen hj_lt
    (valLE_congr (valEq_symm heq3) (valEq_symm hshift) (valLE_refl _)) ?_
  ipra_enter [hi] with [hm, hc, heq2] using [subst_valLT, subst_gaussWeight,
    subst_gaussMinIdx, subst_valAdd, subst_valIsFin, subst_valEq, subst_le,
    gvs_subst_up_shift, gvs_subst_up_shift']
  have hlt_f := gaussMinIdx_strict_before f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hi
  have hlt_f' := valLT_congr (gaussVal_eq_minIdx f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hm)
    (valEq_refl (gaussWeight f (var 0) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))) hlt_f
  have hlt_add := valAdd_lt_right (Syn.shift c) hc hlt_f'
  have hm1 := gaussMinIdx_lt f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hm
  have him := gvs_lt_trans hi hm1
  have hwg2 := valEq_trans (valAdd_congr (h.allOpen.wk.impE him)
      (valEq_refl (valFin (var 0 * Syn.shift sNum) (Syn.shift sDen))))
    (valAdd_assoc (Syn.shift c) (inst2 f (var 0) (Syn.shift x))
      (valFin (var 0 * Syn.shift sNum) (Syn.shift sDen)))
  exact valLT_congr (valEq_symm heq2) (valEq_symm hwg2) hlt_add

theorem gaussMaxIdx_shift_const (f g : PTm 2) {m : PTm n} (x y c sNum sDen : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] valIsFin c)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valEq (inst2 g (var 0) (Syn.shift y))
        (valAdd (Syn.shift c) (inst2 f (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] gaussMaxIdx g m y sNum sDen ≐ gaussMaxIdx f m x sNum sDen := by
  have hshift := gaussVal_shift_const f g x y c sNum sDen hm h
  have hj_lt := gaussMaxIdx_lt f x sNum sDen hm
  have hinst : Γ ⊢[PRAAx] lt (gaussMaxIdx f m x sNum sDen) m ⟶
      valEq (inst2 g (gaussMaxIdx f m x sNum sDen) y)
        (valAdd c (inst2 f (gaussMaxIdx f m x sNum sDen) x)) := by
    simpa only [Fm.subst_imp, subst_lt, subst_valEq, subst_valAdd, subst_inst2,
      Syn.subst_var, Syn.inst_zero, gvs_subst_inst_shift, Syn.shift] using Prf.allE (gaussMaxIdx f m x sNum sDen) h
  have heq1 := valAdd_congr (hinst.impE hj_lt) (valEq_refl (valFin (gaussMaxIdx f m x sNum sDen * sNum) sDen))
  have heq2 : Γ ⊢[PRAAx] valEq (gaussWeight g (gaussMaxIdx f m x sNum sDen) y sNum sDen)
      (valAdd c (gaussWeight f (gaussMaxIdx f m x sNum sDen) x sNum sDen)) :=
    valEq_trans heq1 (valAdd_assoc c (inst2 f (gaussMaxIdx f m x sNum sDen) x) _)
  have heq3 := valEq_trans heq2 (valAdd_congr (valEq_refl c) (valEq_symm (gaussVal_eq_maxIdx f x sNum sDen hm)))
  refine gaussMaxIdx_unique g y sNum sDen hj_lt
    (valLE_congr (valEq_symm heq3) (valEq_symm hshift) (valLE_refl _)) ?_
  ipra_enter [hgt] with [hm, hc, heq2] using [subst_valLT, subst_gaussWeight,
    subst_gaussMaxIdx, subst_valAdd, subst_valIsFin, subst_valEq, subst_le,
    gvs_subst_up_shift, gvs_subst_up_shift']
  refine .impI ?_
  refine gvs_with_hyp0 fun hlt_m => ?_
  have hlt_f := gaussMaxIdx_strict_after f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hgt.wk hlt_m
  have hlt_f' := valLT_congr (gaussVal_eq_maxIdx f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hm.wk)
    (valEq_refl (gaussWeight f (var 0) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))) hlt_f
  have hlt_add := valAdd_lt_right (Syn.shift c) hc.wk hlt_f'
  have hwg2 := valEq_trans (valAdd_congr (h.allOpen.wk.wk.impE hlt_m)
      (valEq_refl (valFin (var 0 * Syn.shift sNum) (Syn.shift sDen))))
    (valAdd_assoc (Syn.shift c) (inst2 f (var 0) (Syn.shift x))
      (valFin (var 0 * Syn.shift sNum) (Syn.shift sDen)))
  exact valLT_congr (valEq_symm heq2.wk) (valEq_symm hwg2) hlt_add

theorem gaussSegLen_shift_const (f g : PTm 2) {m : PTm n} (x y c sNum sDen : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] valIsFin c)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valEq (inst2 g (var 0) (Syn.shift y))
        (valAdd (Syn.shift c) (inst2 f (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] gaussSegLen g m y sNum sDen ≐ gaussSegLen f m x sNum sDen :=
  congrMonus (gaussMaxIdx_shift_const f g x y c sNum sDen hm hc h)
    (gaussMinIdx_shift_const f g x y c sNum sDen hm hc h)

theorem gaussVal_supporting_line (f : PTm 2) {k m : PTm n} (x sNum sDen : PTm n)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] valLE (gaussVal f m x sNum sDen)
      (valAdd (inst2 f k x) (valFin (k * sNum) sDen)) :=
  gaussVal_le_weight f x sNum sDen hk

theorem gaussVal_supporting_line_lower_left (f : PTm 2) {i k m : PTm n} (x sNum sDen : PTm n)
    (hk : Γ ⊢[PRAAx] lt k m) (hi : Γ ⊢[PRAAx] lt i m) (hle : Γ ⊢[PRAAx] le i k)
    (hd : Γ ⊢[PRAAx] le one sDen)
    (hach : Γ ⊢[PRAAx] valLE (gaussWeight f k x sNum sDen) (gaussVal f m x sNum sDen)) :
    Γ ⊢[PRAAx] valLE (valAdd (inst2 f k x) (valFin (monus k i * sNum) sDen)) (inst2 f i x) := by
  have _ := hk
  have hle_i := valLE_trans hach (gaussVal_le_weight f x sNum sDen hi)
  have hsplit : Γ ⊢[PRAAx] valEq (valFin (k * sNum) sDen)
      (valAdd (valFin (i * sNum) sDen) (valFin (monus k i * sNum) sDen)) := by
    refine valEq_symm (valEq_trans (valAdd_valFin (i * sNum) sDen (monus k i * sNum) sDen hd hd) ?_)
    refine valEq_valFin (i * sNum * sDen + monus k i * sNum * sDen) (sDen * sDen) (k * sNum) sDen
      (gvs_one_le_mul hd hd) hd ?_
    have hk_eq := eq_add_of_le hle
    have hmul : Γ ⊢[PRAAx] (i * sNum * sDen + monus k i * sNum * sDen) * sDen ≐
        (i + monus k i) * sNum * (sDen * sDen) := by ipra_ring
    exact hmul.eqTrans (congrMul (congrMul hk_eq.eqSymm (.eqRefl sNum)) (.eqRefl (sDen * sDen)))
  have hl := valEq_trans (valAdd_congr (valEq_refl (inst2 f k x)) hsplit)
    (valEq_symm (valAdd_assoc (inst2 f k x) (valFin (i * sNum) sDen) (valFin (monus k i * sNum) sDen)))
  have hre := valEq_trans hl (valAdd_congr (valAdd_comm (inst2 f k x) (valFin (i * sNum) sDen)) (valEq_refl _))
  have hre2 := valEq_trans hre (valAdd_assoc (valFin (i * sNum) sDen) (inst2 f k x) (valFin (monus k i * sNum) sDen))
  have hle_add := valLE_congr hre2 (valAdd_comm (inst2 f i x) (valFin (i * sNum) sDen)) hle_i
  exact valAdd_cancel_le_right (valFin_isFin _ _) (valLE_congr (valAdd_comm _ _) (valAdd_comm _ _) hle_add)

theorem gaussVal_supporting_line_lower_right (f : PTm 2) {i k m : PTm n} (x sNum sDen : PTm n)
    (hk : Γ ⊢[PRAAx] lt k m) (hi : Γ ⊢[PRAAx] lt i m) (hle : Γ ⊢[PRAAx] le k i)
    (hd : Γ ⊢[PRAAx] le one sDen)
    (hach : Γ ⊢[PRAAx] valLE (gaussWeight f k x sNum sDen) (gaussVal f m x sNum sDen)) :
    Γ ⊢[PRAAx] valLE (inst2 f k x) (valAdd (inst2 f i x) (valFin (monus i k * sNum) sDen)) := by
  have _ := hk
  have hle_i := valLE_trans hach (gaussVal_le_weight f x sNum sDen hi)
  have hsplit : Γ ⊢[PRAAx] valEq (valFin (i * sNum) sDen)
      (valAdd (valFin (k * sNum) sDen) (valFin (monus i k * sNum) sDen)) := by
    refine valEq_symm (valEq_trans (valAdd_valFin (k * sNum) sDen (monus i k * sNum) sDen hd hd) ?_)
    refine valEq_valFin (k * sNum * sDen + monus i k * sNum * sDen) (sDen * sDen) (i * sNum) sDen
      (gvs_one_le_mul hd hd) hd ?_
    have hi_eq := eq_add_of_le hle
    have hmul : Γ ⊢[PRAAx] (k * sNum * sDen + monus i k * sNum * sDen) * sDen ≐
        (k + monus i k) * sNum * (sDen * sDen) := by ipra_ring
    exact hmul.eqTrans (congrMul (congrMul hi_eq.eqSymm (.eqRefl sNum)) (.eqRefl (sDen * sDen)))
  have hr := valEq_trans (valAdd_congr (valEq_refl (inst2 f i x)) hsplit)
    (valEq_symm (valAdd_assoc (inst2 f i x) (valFin (k * sNum) sDen) (valFin (monus i k * sNum) sDen)))
  have hre := valEq_trans hr (valAdd_congr (valAdd_comm (inst2 f i x) (valFin (k * sNum) sDen)) (valEq_refl _))
  have hre2 := valEq_trans hre (valAdd_assoc (valFin (k * sNum) sDen) (inst2 f i x) (valFin (monus i k * sNum) sDen))
  have hle_add := valLE_congr (valAdd_comm (inst2 f k x) (valFin (k * sNum) sDen)) hre2 hle_i
  exact valAdd_cancel_le_right (valFin_isFin _ _) (valLE_congr (valAdd_comm _ _) (valAdd_comm _ _) hle_add)

theorem gaussMaxIdx_le_gaussMinIdx_of_slope_lt (f : PTm 2) {m : PTm n}
    (x sNum₁ sDen₁ sNum₂ sDen₂ : PTm n)
    (hd₁ : Γ ⊢[PRAAx] le one sDen₁) (hd₂ : Γ ⊢[PRAAx] le one sDen₂)
    (hfin : Γ ⊢[PRAAx] valIsFin (gaussVal f m x sNum₁ sDen₁))
    (hs : Γ ⊢[PRAAx] lt (sNum₁ * sDen₂) (sNum₂ * sDen₁)) :
    Γ ⊢[PRAAx] le (gaussMaxIdx f m x sNum₂ sDen₂) (gaussMinIdx f m x sNum₁ sDen₁) := by
  have hm := gaussVal_one_le_of_isFin f x sNum₁ sDen₁ hfin
  have hfin₂ := gaussVal_isFin_mono_slope f x sNum₁ sDen₁ sNum₂ sDen₂ hfin
  have hmin_fin := gaussMinIdx_isFin_of_val_isFin f x sNum₁ sDen₁ hfin
  have hmax_fin := gaussMaxIdx_isFin_of_val_isFin f x sNum₂ sDen₂ hfin₂
  have hi₁_lt := gaussMinIdx_lt f x sNum₁ sDen₁ hm
  have hi₂_lt := gaussMaxIdx_lt f x sNum₂ sDen₂ hm
  ipra_cases (gvs_le_or_lt (gaussMaxIdx f m x sNum₂ sDen₂) (gaussMinIdx f m x sNum₁ sDen₁)) as [hle, hlt]
      with [hd₁, hd₂, hs, hm, hmin_fin, hmax_fin, hi₁_lt, hi₂_lt]
  · exact hle
  · have h1 := valLE_trans (gaussVal_eq_minIdx f x sNum₁ sDen₁ hm).andE₂ (gaussVal_le_weight f x sNum₁ sDen₁ hi₂_lt)
    have h2 := valLE_trans (gaussVal_eq_maxIdx f x sNum₂ sDen₂ hm).andE₂ (gaussVal_le_weight f x sNum₂ sDen₂ hi₁_lt)
    have hsum := valAdd_mono h1 h2
    let i₁ := gaussMinIdx f m x sNum₁ sDen₁
    let i₂ := gaussMaxIdx f m x sNum₂ sDen₂
    let v₁ := inst2 f i₁ x
    let v₂ := inst2 f i₂ x
    have hl : (lt i₁ i₂ :: Γ) ⊢[PRAAx] valEq (valAdd (valAdd v₁ (valFin (i₁ * sNum₁) sDen₁)) (valAdd v₂ (valFin (i₂ * sNum₂) sDen₂)))
        (valAdd (valAdd (valFin (i₁ * sNum₁) sDen₁) (valFin (i₂ * sNum₂) sDen₂)) (valAdd v₁ v₂)) :=
      valEq_trans (gvs_valAdd_four_swap v₁ (valFin (i₁ * sNum₁) sDen₁) v₂ (valFin (i₂ * sNum₂) sDen₂))
        (valAdd_comm (valAdd v₁ v₂) (valAdd (valFin (i₁ * sNum₁) sDen₁) (valFin (i₂ * sNum₂) sDen₂)))
    have hr : (lt i₁ i₂ :: Γ) ⊢[PRAAx] valEq (valAdd (valAdd v₂ (valFin (i₂ * sNum₁) sDen₁)) (valAdd v₁ (valFin (i₁ * sNum₂) sDen₂)))
        (valAdd (valAdd (valFin (i₂ * sNum₁) sDen₁) (valFin (i₁ * sNum₂) sDen₂)) (valAdd v₁ v₂)) :=
      valEq_trans (gvs_valAdd_four_swap v₂ (valFin (i₂ * sNum₁) sDen₁) v₁ (valFin (i₁ * sNum₂) sDen₂))
        (valEq_trans (valAdd_comm (valAdd v₂ v₁) (valAdd (valFin (i₂ * sNum₁) sDen₁) (valFin (i₁ * sNum₂) sDen₂)))
          (valAdd_congr (valEq_refl _) (valAdd_comm v₂ v₁)))
    have hc_fin : (lt i₁ i₂ :: Γ) ⊢[PRAAx] valIsFin (valAdd v₁ v₂) := valAdd_isFin hmin_fin hmax_fin
    have hcancel := valAdd_cancel_le_right hc_fin (valLE_congr hl hr hsum)
    have hf_l := valAdd_valFin (i₁ * sNum₁) sDen₁ (i₂ * sNum₂) sDen₂ hd₁ hd₂
    have hf_r := valAdd_valFin (i₂ * sNum₁) sDen₁ (i₁ * sNum₂) sDen₂ hd₁ hd₂
    have hfin_le := valLE_congr hf_l hf_r hcancel
    have hnat_le := valLE_valFin_elim (gvs_one_le_mul hd₁ hd₂) (gvs_one_le_mul hd₁ hd₂) hfin_le
    have hid := eq_add_of_le (le_of_lt hlt)
    have hsd := eq_add_of_le (le_of_lt hs)
    have hi_diff := Common.pos_of_one_le (Common.one_le_monus_of_lt _ _ hlt)
    have hs_diff := Common.pos_of_one_le (Common.one_le_monus_of_lt _ _ hs)
    have hcontra_le : (lt i₁ i₂ :: Γ) ⊢[PRAAx] le (i₂ * (sNum₁ * sDen₂) + i₁ * (sNum₂ * sDen₁) +
        (succ (pred (monus i₂ i₁))) * (succ (pred (monus (sNum₂ * sDen₁) (sNum₁ * sDen₂)))))
        (i₂ * (sNum₁ * sDen₂) + i₁ * (sNum₂ * sDen₁)) := by
      have hid' := hid.eqTrans (congrAdd (.eqRefl i₁) hi_diff)
      have hsd' := hsd.eqTrans (congrAdd (.eqRefl _) hs_diff)
      have hl_nat : (lt i₁ i₂ :: Γ) ⊢[PRAAx] (i₁ * sNum₁ * sDen₂ + i₂ * sNum₂ * sDen₁) * (sDen₁ * sDen₂) ≐
          (i₂ * (sNum₁ * sDen₂) + i₁ * (sNum₂ * sDen₁) +
            succ (pred (monus i₂ i₁)) * succ (pred (monus (sNum₂ * sDen₁) (sNum₁ * sDen₂)))) * (sDen₁ * sDen₂) := by
        have ha : (lt i₁ i₂ :: Γ) ⊢[PRAAx] i₁ * sNum₁ * sDen₂ + i₂ * sNum₂ * sDen₁ ≐
            i₁ * (sNum₁ * sDen₂) + i₂ * (sNum₂ * sDen₁) := by ipra_ring
        have hstep1 := ha.eqTrans (congrAdd (.eqRefl _) (congrMul hid' hsd'))
        have hrev : (lt i₁ i₂ :: Γ) ⊢[PRAAx]
            i₂ * (sNum₁ * sDen₂) + i₁ * (sNum₂ * sDen₁) +
              succ (pred (monus i₂ i₁)) * succ (pred (monus (sNum₂ * sDen₁) (sNum₁ * sDen₂))) ≐
            (i₁ + succ (pred (monus i₂ i₁))) * (sNum₁ * sDen₂) +
              i₁ * (sNum₁ * sDen₂ + succ (pred (monus (sNum₂ * sDen₁) (sNum₁ * sDen₂)))) +
              succ (pred (monus i₂ i₁)) * succ (pred (monus (sNum₂ * sDen₁) (sNum₁ * sDen₂))) :=
          congrAdd (congrAdd (congrMul hid' (.eqRefl _)) (congrMul (.eqRefl i₁) hsd')) (.eqRefl _)
        have hring : (lt i₁ i₂ :: Γ) ⊢[PRAAx]
            i₁ * (sNum₁ * sDen₂) +
              (i₁ + succ (pred (monus i₂ i₁))) * (sNum₁ * sDen₂ + succ (pred (monus (sNum₂ * sDen₁) (sNum₁ * sDen₂)))) ≐
            (i₁ + succ (pred (monus i₂ i₁))) * (sNum₁ * sDen₂) +
              i₁ * (sNum₁ * sDen₂ + succ (pred (monus (sNum₂ * sDen₁) (sNum₁ * sDen₂)))) +
              succ (pred (monus i₂ i₁)) * succ (pred (monus (sNum₂ * sDen₁) (sNum₁ * sDen₂))) := by ipra_ring
        exact congrMul (hstep1.eqTrans (hring.eqTrans hrev.eqSymm)) (.eqRefl (sDen₁ * sDen₂))
      have hr_nat : (lt i₁ i₂ :: Γ) ⊢[PRAAx] (i₂ * sNum₁ * sDen₂ + i₁ * sNum₂ * sDen₁) * (sDen₁ * sDen₂) ≐
          (i₂ * (sNum₁ * sDen₂) + i₁ * (sNum₂ * sDen₁)) * (sDen₁ * sDen₂) := by ipra_ring
      have hden_pos := gvs_one_le_mul hd₁ hd₂
      have hden_succ := Common.pos_of_one_le hden_pos
      have hmul_le := le_congr hl_nat hr_nat hnat_le
      exact mul_le_cancel_at hden_succ (le_congr (mul_comm _ _) (mul_comm _ _) hmul_le)
    have hpos_prod := gvs_one_le_mul (Γ := lt i₁ i₂ :: Γ) (Common.one_le_succ (pred (monus i₂ i₁)))
      (Common.one_le_succ (pred (monus (sNum₂ * sDen₁) (sNum₁ * sDen₂))))
    have hnot : (lt i₁ i₂ :: Γ) ⊢[PRAAx] lt
        (i₂ * (sNum₁ * sDen₂) + i₁ * (sNum₂ * sDen₁))
        (i₂ * (sNum₁ * sDen₂) + i₁ * (sNum₂ * sDen₁) +
          succ (pred (monus i₂ i₁)) * succ (pred (monus (sNum₂ * sDen₁) (sNum₁ * sDen₂)))) :=
      le_congr (by ipra_ring) (.eqRefl _)
        (add_le_add_left (i₂ * (sNum₁ * sDen₂) + i₁ * (sNum₂ * sDen₁)) hpos_prod)
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hnot hcontra_le))

/-! ## Section 3: Cauchy Product, Ultrametric Gauss's Lemma & Linear Factor -/

/-- Characteristic mask `0` iff `i ≤ k ∧ i < m₁ ∧ (k ∸ i) < m₂`. -/
def cauchyMask (i k m₁ m₂ : PTm n) : PTm n :=
  monus i k + monus (succ i) m₁ + monus (succ (monus k i)) m₂

@[simp] theorem subst_cauchyMask {m : ℕ} (σ : Fin n → PTm m) (i k m₁ m₂ : PTm n) :
    Syn.subst σ (cauchyMask i k m₁ m₂) =
      cauchyMask (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ m₁) (Syn.subst σ m₂) := by
  simp only [cauchyMask, PTm.subst_add, PTm.subst_monus, PTm.subst_succ]

theorem cauchyMask_zero_of_valid {i k m₁ m₂ : PTm n}
    (hik : Γ ⊢[PRAAx] le i k) (hm₁ : Γ ⊢[PRAAx] lt i m₁) (hm₂ : Γ ⊢[PRAAx] lt (monus k i) m₂) :
    Γ ⊢[PRAAx] cauchyMask i k m₁ m₂ ≐ zero := by
  unfold cauchyMask
  exact (congrAdd (congrAdd hik hm₁) hm₂).eqTrans (by ipra_ring)

theorem cauchyMask_elim {i k m₁ m₂ : PTm n}
    (h : Γ ⊢[PRAAx] cauchyMask i k m₁ m₂ ≐ zero) :
    Γ ⊢[PRAAx] le i k ⋏ (lt i m₁ ⋏ lt (monus k i) m₂) := by
  unfold cauchyMask at h
  have h12 := Common.add_eq_zero_left h
  have h3 := Common.add_eq_zero_right h
  exact .andI (Common.add_eq_zero_left h12) (.andI (Common.add_eq_zero_right h12) h3)

theorem cauchyMask_pos_of_invalid {i k m₁ m₂ : PTm n}
    (h : Γ ⊢[PRAAx] neg (le i k ⋏ (lt i m₁ ⋏ lt (monus k i) m₂))) :
    Γ ⊢[PRAAx] le one (cauchyMask i k m₁ m₂) := by
  ipra_cases (zero_or_succ (cauchyMask i k m₁ m₂)) as [hz, hs] with [h]
  · exact .botE _ (.impE h (cauchyMask_elim hz))
  · exact Order.zero_lt_of_eq_succ hs

/-- Extended valuation `f(i, x) + g(k ∸ i, y)` when `i ≤ k, i < m₁, k ∸ i < m₂`, and `∞` otherwise. -/
def cauchyTermVal (f g : PTm 2) (i k m₁ m₂ x y : PTm n) : PTm n :=
  valIte (cauchyMask i k m₁ m₂) (valAdd (inst2 f i x) (inst2 g (monus k i) y)) valInf

/-- Closed `PTm 2` body packaging `(i, ⟨k, ⟨m₁, ⟨m₂, ⟨x, y⟩⟩⟩⟩)` for `valMinOver`. -/
def cauchyTermValBody (f g : PTm 2) : PTm 2 :=
  cauchyTermVal f g (var 0)
    (fstT (var 1))
    (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1)))))
    (sndT (sndT (sndT (sndT (var 1)))))

/-- Minimum convolution valuation `min_{a+b=k, a<m₁, b<m₂} (f(a,x) + g(b,y))`. -/
def cauchyMin (f g : PTm 2) (k m₁ m₂ x y : PTm n) : PTm n :=
  valMinOver (cauchyTermValBody f g) (succ k) (pairT k (pairT m₁ (pairT m₂ (pairT x y))))

@[simp] theorem subst_cauchyTermVal {m : ℕ} (σ : Fin n → PTm m)
    (f g : PTm 2) (i k m₁ m₂ x y : PTm n) :
    Syn.subst σ (cauchyTermVal f g i k m₁ m₂ x y) =
      cauchyTermVal f g (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ m₁) (Syn.subst σ m₂)
        (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [cauchyTermVal, subst_valIte, subst_cauchyMask, subst_valAdd, subst_inst2,
    PTm.subst_monus, subst_valInf]

@[simp] theorem subst_cauchyMin {m : ℕ} (σ : Fin n → PTm m)
    (f g : PTm 2) (k m₁ m₂ x y : PTm n) :
    Syn.subst σ (cauchyMin f g k m₁ m₂ x y) =
      cauchyMin f g (Syn.subst σ k) (Syn.subst σ m₁) (Syn.subst σ m₂)
        (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [cauchyMin, subst_valMinOver, PTm.subst_succ, subst_pairT]

theorem cauchyTermVal_valid (f g : PTm 2) {i k m₁ m₂ : PTm n} (x y : PTm n)
    (hik : Γ ⊢[PRAAx] le i k) (hm₁ : Γ ⊢[PRAAx] lt i m₁) (hm₂ : Γ ⊢[PRAAx] lt (monus k i) m₂) :
    Γ ⊢[PRAAx] cauchyTermVal f g i k m₁ m₂ x y ≐ valAdd (inst2 f i x) (inst2 g (monus k i) y) :=
  valIte_zero _ _ (cauchyMask_zero_of_valid hik hm₁ hm₂)

theorem cauchyTermVal_invalid (f g : PTm 2) {i k m₁ m₂ : PTm n} (x y : PTm n)
    (h : Γ ⊢[PRAAx] neg (le i k ⋏ (lt i m₁ ⋏ lt (monus k i) m₂))) :
    Γ ⊢[PRAAx] cauchyTermVal f g i k m₁ m₂ x y ≐ valInf :=
  valIte_pos _ _ (cauchyMask_pos_of_invalid h)

theorem cauchyTermValBody_eval (f g : PTm 2) (i k m₁ m₂ x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (cauchyTermValBody f g) i (pairT k (pairT m₁ (pairT m₂ (pairT x y)))) ≐
      cauchyTermVal f g i k m₁ m₂ x y := by
  change Γ ⊢[PRAAx]
    Syn.subst ![i, pairT k (pairT m₁ (pairT m₂ (pairT x y)))] (cauchyTermValBody f g) ≐
      cauchyTermVal f g i k m₁ m₂ x y
  rw [cauchyTermValBody]
  simp only [subst_cauchyTermVal, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    subst_fstT, subst_sndT]
  have hk := fst_pair (Γ := Γ) k (pairT m₁ (pairT m₂ (pairT x y)))
  have hs1 := snd_pair (Γ := Γ) k (pairT m₁ (pairT m₂ (pairT x y)))
  have hm₁ := (congrFst hs1).eqTrans (fst_pair m₁ (pairT m₂ (pairT x y)))
  have hs2 := (congrSnd hs1).eqTrans (snd_pair m₁ (pairT m₂ (pairT x y)))
  have hm₂ := (congrFst hs2).eqTrans (fst_pair m₂ (pairT x y))
  have hs3 := (congrSnd hs2).eqTrans (snd_pair m₂ (pairT x y))
  have hx := (congrFst hs3).eqTrans (fst_pair x y)
  have hy := (congrSnd hs3).eqTrans (snd_pair x y)
  ipra_congr (cauchyTermVal f g (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl i, hk, hm₁, hm₂, hx, hy]

theorem cauchyMin_le_term (f g : PTm 2) {a b m₁ m₂ : PTm n} (x y : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m₁) (hb : Γ ⊢[PRAAx] lt b m₂) :
    Γ ⊢[PRAAx] valLE (cauchyMin f g (a + b) m₁ m₂ x y) (valAdd (inst2 f a x) (inst2 g b y)) := by
  have hik : Γ ⊢[PRAAx] le a (a + b) := le_add_right a b
  have hlt : Γ ⊢[PRAAx] lt a (succ (a + b)) := lt_of_le_of_lt hik (gvs_lt_succ_self (a + b))
  have hsub : Γ ⊢[PRAAx] monus (a + b) a ≐ b :=
    (congrMonus (add_comm a b) (.eqRefl a)).eqTrans (add_monus b a)
  have hbm : Γ ⊢[PRAAx] lt (monus (a + b) a) m₂ := lt_congr hsub.eqSymm (.eqRefl m₂) hb
  have hbody := cauchyTermValBody_eval (Γ := Γ) f g a (a + b) m₁ m₂ x y
  have hvalid := cauchyTermVal_valid f g x y hik ha hbm
  have hgb := congrInst2 g hsub (.eqRefl y)
  have hfull := (hbody.eqTrans hvalid).eqTrans (congrValAdd (.eqRefl _) hgb)
  exact valLE_congr (valEq_refl _) (valEq_of_eq hfull)
    (valMinOver_le (cauchyTermValBody f g) (pairT (a + b) (pairT m₁ (pairT m₂ (pairT x y)))) hlt)

private theorem gvs_valFin_split_eq {a k : PTm n} (sNum sDen : PTm n)
    (hd : Γ ⊢[PRAAx] le one sDen) (hk_eq : Γ ⊢[PRAAx] k ≐ a + monus k a) :
    Γ ⊢[PRAAx] valEq (valFin (k * sNum) sDen)
      (valAdd (valFin (a * sNum) sDen) (valFin (monus k a * sNum) sDen)) := by
  refine valEq_symm (valEq_trans (valAdd_valFin (a * sNum) sDen (monus k a * sNum) sDen hd hd) ?_)
  refine valEq_valFin (a * sNum * sDen + monus k a * sNum * sDen) (sDen * sDen) (k * sNum) sDen
    (gvs_one_le_mul hd hd) hd ?_
  have hr : Γ ⊢[PRAAx] (a * sNum * sDen + monus k a * sNum * sDen) * sDen ≐
      (a + monus k a) * sNum * (sDen * sDen) := by ipra_ring
  exact hr.eqTrans (congrMul (congrMul hk_eq.eqSymm (.eqRefl sNum)) (.eqRefl (sDen * sDen)))

private theorem cauchyTermVal_weight_ge (f g : PTm 2) {i k : PTm n} (m₁ m₂ : PTm n)
    (x y sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hi : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] valLE (valAdd (gaussVal f m₁ x sNum sDen) (gaussVal g m₂ y sNum sDen))
      (valAdd (cauchyTermVal f g i k m₁ m₂ x y) (valFin (k * sNum) sDen)) := by
  have _ := Order.le_of_lt_succ hi
  ipra_cases (zero_or_succ (cauchyMask i k m₁ m₂)) as [hm0, hms] with [hd]
  · ipra_obtain ⟨hik, ⟨hm₁, hm₂⟩⟩ := cauchyMask_elim hm0
    have hvalid := cauchyTermVal_valid f g x y hik hm₁ hm₂
    have hks_eq := gvs_valFin_split_eq sNum sDen hd (eq_add_of_le hik)
    have hrearr := valEq_trans (valAdd_congr (valEq_of_eq hvalid) hks_eq)
      (gvs_valAdd_four_swap (inst2 f i x) (inst2 g (monus k i) y)
        (valFin (i * sNum) sDen) (valFin (monus k i * sNum) sDen))
    have hmono := valAdd_mono (gaussVal_le_weight f x sNum sDen hm₁)
      (gaussVal_le_weight g y sNum sDen hm₂)
    exact valLE_congr (valEq_refl _) (valEq_symm hrearr) hmono
  · have hpos := Order.zero_lt_of_eq_succ hms
    have hinf := valIte_pos (valAdd (inst2 f i x) (inst2 g (monus k i) y)) (valInf : PTm n) hpos
    exact valLE_inf_right _ (valAdd_inf_left _ (gvs_valIsInf_of_eq_inf hinf))

theorem gaussVal_cauchy_ge (f g h : PTm 2) {k m₁ m₂ : PTm n}
    (x y z sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hge : Γ ⊢[PRAAx] valLE (cauchyMin f g k m₁ m₂ x y) (inst2 h k z)) :
    Γ ⊢[PRAAx] valLE (valAdd (gaussVal f m₁ x sNum sDen) (gaussVal g m₂ y sNum sDen))
      (gaussWeight h k z sNum sDen) := by
  have hm_ge : Γ ⊢[PRAAx] valLE (valAdd (gaussVal f m₁ x sNum sDen) (gaussVal g m₂ y sNum sDen))
      (valAdd (cauchyMin f g k m₁ m₂ x y) (valFin (k * sNum) sDen)) := by
    have hk_pos : Γ ⊢[PRAAx] le one (succ k) := Common.one_le_succ k
    let arg := valArgmin (cauchyTermValBody f g) (succ k) (pairT k (pairT m₁ (pairT m₂ (pairT x y))))
    have harg_lt : Γ ⊢[PRAAx] lt arg (succ k) :=
      valArgmin_lt (cauchyTermValBody f g) (pairT k (pairT m₁ (pairT m₂ (pairT x y)))) hk_pos
    have hmin_eq : Γ ⊢[PRAAx] valEq (cauchyMin f g k m₁ m₂ x y)
        (cauchyTermVal f g arg k m₁ m₂ x y) :=
      valEq_trans (valMinOver_eq_valArgmin (cauchyTermValBody f g)
          (pairT k (pairT m₁ (pairT m₂ (pairT x y)))) hk_pos)
        (valEq_of_eq (cauchyTermValBody_eval f g arg k m₁ m₂ x y))
    have hstep := cauchyTermVal_weight_ge f g m₁ m₂ x y sNum sDen hd harg_lt
    exact valLE_congr (valEq_refl _)
      (valAdd_congr (valEq_symm hmin_eq) (valEq_refl _)) hstep
  exact valLE_trans hm_ge (valAdd_mono hge (valLE_refl _))

theorem gaussVal_cauchy_strict_before (f g h : PTm 2) {k m₁ m₂ : PTm n}
    (x y z sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal f m₁ x sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal g m₂ y sNum sDen))
    (hk_lt : Γ ⊢[PRAAx] lt k (gaussMinIdx f m₁ x sNum sDen + gaussMinIdx g m₂ y sNum sDen))
    (hge : Γ ⊢[PRAAx] valLE (cauchyMin f g k m₁ m₂ x y) (inst2 h k z)) :
    Γ ⊢[PRAAx] valLT (valAdd (gaussVal f m₁ x sNum sDen) (gaussVal g m₂ y sNum sDen))
      (gaussWeight h k z sNum sDen) := by
  have hk_pos : Γ ⊢[PRAAx] le one (succ k) := Common.one_le_succ k
  let arg := valArgmin (cauchyTermValBody f g) (succ k) (pairT k (pairT m₁ (pairT m₂ (pairT x y))))
  have harg_lt : Γ ⊢[PRAAx] lt arg (succ k) :=
    valArgmin_lt (cauchyTermValBody f g) (pairT k (pairT m₁ (pairT m₂ (pairT x y)))) hk_pos
  have hmin_eq : Γ ⊢[PRAAx] valEq (cauchyMin f g k m₁ m₂ x y) (cauchyTermVal f g arg k m₁ m₂ x y) :=
    valEq_trans (valMinOver_eq_valArgmin (cauchyTermValBody f g)
        (pairT k (pairT m₁ (pairT m₂ (pairT x y)))) hk_pos)
      (valEq_of_eq (cauchyTermValBody_eval f g arg k m₁ m₂ x y))
  have hstrict_term : Γ ⊢[PRAAx] valLT (valAdd (gaussVal f m₁ x sNum sDen) (gaussVal g m₂ y sNum sDen))
      (valAdd (cauchyTermVal f g arg k m₁ m₂ x y) (valFin (k * sNum) sDen)) := by
    ipra_cases (zero_or_succ (cauchyMask arg k m₁ m₂)) as [hm0, hms]
        with [hd, hfin_f, hfin_g, hk_lt, harg_lt]
    · ipra_obtain ⟨hik, ⟨hm₁, hm₂⟩⟩ := cauchyMask_elim hm0
      have hvalid := cauchyTermVal_valid f g x y hik hm₁ hm₂
      have hk_eq := eq_add_of_le hik
      have hks_eq := gvs_valFin_split_eq sNum sDen hd hk_eq
      have hrearr := valEq_trans (valAdd_congr (valEq_of_eq hvalid) hks_eq)
        (gvs_valAdd_four_swap (inst2 f arg x) (inst2 g (monus k arg) y)
          (valFin (arg * sNum) sDen) (valFin (monus k arg * sNum) sDen))
      ipra_cases (lt_or_le arg (gaussMinIdx f m₁ x sNum sDen)) as [ha_lt, ha_ge]
          with [hfin_f, hfin_g, hk_lt, hk_eq, hrearr, hm₁, hm₂]
      · have hlt_a := gaussMinIdx_strict_before f x sNum sDen ha_lt
        have hle_b := gaussVal_le_weight g y sNum sDen hm₂
        exact valLT_congr (valEq_refl _) (valEq_symm hrearr)
          (valAdd_lt_add_of_le_left hfin_g hlt_a hle_b)
      · ipra_cases (lt_or_le (monus k arg) (gaussMinIdx g m₂ y sNum sDen)) as [hb_lt, hb_ge]
            with [hfin_f, hk_lt, hk_eq, ha_ge, hrearr, hm₁]
        · have hle_a := gaussVal_le_weight f x sNum sDen hm₁
          have hlt_b := gaussMinIdx_strict_before g y sNum sDen hb_lt
          exact valLT_congr (valEq_refl _) (valEq_symm hrearr)
            (valAdd_lt_add_of_le_right hfin_f hle_a hlt_b)
        · have hsum_le := Common.add_le_add ha_ge hb_ge
          have hle_k := le_congr (.eqRefl _) hk_eq.eqSymm hsum_le
          exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt hle_k hk_lt))
    · have hpos := Order.zero_lt_of_eq_succ hms
      have hinf := valIte_pos (valAdd (inst2 f arg x) (inst2 g (monus k arg) y)) (valInf : PTm n) hpos
      exact gvs_valLT_inf (valAdd_isFin hfin_f hfin_g)
        (valAdd_inf_left (valFin (k * sNum) sDen) (gvs_valIsInf_of_eq_inf hinf))
  have hlt_min := valLT_congr (valEq_refl _)
    (valAdd_congr (valEq_symm hmin_eq) (valEq_refl _)) hstrict_term
  exact valLT_of_lt_of_le hlt_min (valAdd_mono hge (valLE_refl _))

theorem gaussVal_cauchy_strict_after (f g h : PTm 2) {k m₁ m₂ : PTm n}
    (x y z sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal f m₁ x sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal g m₂ y sNum sDen))
    (hk_gt : Γ ⊢[PRAAx] lt (gaussMaxIdx f m₁ x sNum sDen + gaussMaxIdx g m₂ y sNum sDen) k)
    (hge : Γ ⊢[PRAAx] valLE (cauchyMin f g k m₁ m₂ x y) (inst2 h k z)) :
    Γ ⊢[PRAAx] valLT (valAdd (gaussVal f m₁ x sNum sDen) (gaussVal g m₂ y sNum sDen))
      (gaussWeight h k z sNum sDen) := by
  have hk_pos : Γ ⊢[PRAAx] le one (succ k) := Common.one_le_succ k
  let arg := valArgmin (cauchyTermValBody f g) (succ k) (pairT k (pairT m₁ (pairT m₂ (pairT x y))))
  have harg_lt : Γ ⊢[PRAAx] lt arg (succ k) :=
    valArgmin_lt (cauchyTermValBody f g) (pairT k (pairT m₁ (pairT m₂ (pairT x y)))) hk_pos
  have hmin_eq : Γ ⊢[PRAAx] valEq (cauchyMin f g k m₁ m₂ x y) (cauchyTermVal f g arg k m₁ m₂ x y) :=
    valEq_trans (valMinOver_eq_valArgmin (cauchyTermValBody f g)
        (pairT k (pairT m₁ (pairT m₂ (pairT x y)))) hk_pos)
      (valEq_of_eq (cauchyTermValBody_eval f g arg k m₁ m₂ x y))
  have hstrict_term : Γ ⊢[PRAAx] valLT (valAdd (gaussVal f m₁ x sNum sDen) (gaussVal g m₂ y sNum sDen))
      (valAdd (cauchyTermVal f g arg k m₁ m₂ x y) (valFin (k * sNum) sDen)) := by
    ipra_cases (zero_or_succ (cauchyMask arg k m₁ m₂)) as [hm0, hms]
        with [hd, hfin_f, hfin_g, hk_gt, harg_lt]
    · ipra_obtain ⟨hik, ⟨hm₁, hm₂⟩⟩ := cauchyMask_elim hm0
      have hvalid := cauchyTermVal_valid f g x y hik hm₁ hm₂
      have hk_eq := eq_add_of_le hik
      have hks_eq := gvs_valFin_split_eq sNum sDen hd hk_eq
      have hrearr := valEq_trans (valAdd_congr (valEq_of_eq hvalid) hks_eq)
        (gvs_valAdd_four_swap (inst2 f arg x) (inst2 g (monus k arg) y)
          (valFin (arg * sNum) sDen) (valFin (monus k arg * sNum) sDen))
      ipra_cases (lt_or_le (gaussMaxIdx f m₁ x sNum sDen) arg) as [ha_gt, ha_le]
          with [hfin_f, hfin_g, hk_gt, hk_eq, hrearr, hm₁, hm₂]
      · have hlt_a := gaussMaxIdx_strict_after f x sNum sDen ha_gt hm₁
        have hle_b := gaussVal_le_weight g y sNum sDen hm₂
        exact valLT_congr (valEq_refl _) (valEq_symm hrearr)
          (valAdd_lt_add_of_le_left hfin_g hlt_a hle_b)
      · ipra_cases (lt_or_le (gaussMaxIdx g m₂ y sNum sDen) (monus k arg)) as [hb_gt, hb_le]
            with [hfin_f, hk_gt, hk_eq, ha_le, hrearr, hm₁, hm₂]
        · have hle_a := gaussVal_le_weight f x sNum sDen hm₁
          have hlt_b := gaussMaxIdx_strict_after g y sNum sDen hb_gt hm₂
          exact valLT_congr (valEq_refl _) (valEq_symm hrearr)
            (valAdd_lt_add_of_le_right hfin_f hle_a hlt_b)
        · have hsum_le := Common.add_le_add ha_le hb_le
          have hk_le := le_congr hk_eq.eqSymm (.eqRefl _) hsum_le
          exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hk_gt hk_le))
    · have hpos := Order.zero_lt_of_eq_succ hms
      have hinf := valIte_pos (valAdd (inst2 f arg x) (inst2 g (monus k arg) y)) (valInf : PTm n) hpos
      exact gvs_valLT_inf (valAdd_isFin hfin_f hfin_g)
        (valAdd_inf_left (valFin (k * sNum) sDen) (gvs_valIsInf_of_eq_inf hinf))
  have hlt_min := valLT_congr (valEq_refl _)
    (valAdd_congr (valEq_symm hmin_eq) (valEq_refl _)) hstrict_term
  exact valLT_of_lt_of_le hlt_min (valAdd_mono hge (valLE_refl _))

private theorem gauss_cauchy_eq_at_pair (f g h : PTm 2) {j₁ j₂ m₁ m₂ : PTm n}
    (x y z sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hj₁ : Γ ⊢[PRAAx] lt j₁ m₁) (hj₂ : Γ ⊢[PRAAx] lt j₂ m₂)
    (hfin₁ : Γ ⊢[PRAAx] valIsFin (inst2 f j₁ x)) (hfin₂ : Γ ⊢[PRAAx] valIsFin (inst2 g j₂ y))
    (huniq_weight : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift (j₁ + j₂))) ⟶
      neg (var 0 ≐ Syn.shift j₁) ⟶
      valLT (valAdd (gaussWeight f (Syn.shift j₁) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
              (gaussWeight g (Syn.shift j₂) (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen)))
        (valAdd (cauchyTermVal f g (var 0) (Syn.shift (j₁ + j₂)) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
          (valFin (Syn.shift (j₁ + j₂) * Syn.shift sNum) (Syn.shift sDen)))))
    (hheq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift (j₁ + j₂))) ⟶
      neg (var 0 ≐ Syn.shift j₁) ⟶
      valLT (cauchyTermVal f g (Syn.shift j₁) (Syn.shift (j₁ + j₂)) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
        (cauchyTermVal f g (var 0) (Syn.shift (j₁ + j₂)) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))) ⟶
      valEq (inst2 h (j₁ + j₂) z) (valAdd (inst2 f j₁ x) (inst2 g j₂ y))) :
    Γ ⊢[PRAAx] valEq (gaussWeight h (j₁ + j₂) z sNum sDen)
      (valAdd (gaussWeight f j₁ x sNum sDen) (gaussWeight g j₂ y sNum sDen)) := by
  have _ := hfin₁; have _ := hfin₂
  have hj₂_sub : Γ ⊢[PRAAx] monus (j₁ + j₂) j₁ ≐ j₂ :=
    (congrMonus (add_comm j₁ j₂) (.eqRefl j₁)).eqTrans (add_monus j₂ j₁)
  have hj₂_lt' : Γ ⊢[PRAAx] lt (monus (j₁ + j₂) j₁) m₂ := lt_congr hj₂_sub.eqSymm (.eqRefl m₂) hj₂
  have hvalid₁ : Γ ⊢[PRAAx] cauchyTermVal f g j₁ (j₁ + j₂) m₁ m₂ x y ≐
      valAdd (inst2 f j₁ x) (inst2 g j₂ y) := by
    have hv := cauchyTermVal_valid f g x y (le_add_right j₁ j₂) hj₁ hj₂_lt'
    have hgb := congrInst2 g hj₂_sub (.eqRefl y)
    exact hv.eqTrans (congrValAdd (.eqRefl _) hgb)
  have hks_eq : Γ ⊢[PRAAx] valEq (valFin ((j₁ + j₂) * sNum) sDen)
      (valAdd (valFin (j₁ * sNum) sDen) (valFin (j₂ * sNum) sDen)) := by
    refine valEq_symm (valEq_trans (valAdd_valFin (j₁ * sNum) sDen (j₂ * sNum) sDen hd hd) ?_)
    refine valEq_valFin (j₁ * sNum * sDen + j₂ * sNum * sDen) (sDen * sDen) ((j₁ + j₂) * sNum) sDen
      (gvs_one_le_mul hd hd) hd ?_
    ipra_ring
  have hall_lt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift (j₁ + j₂))) ⟶
      neg (var 0 ≐ Syn.shift j₁) ⟶
      valLT (cauchyTermVal f g (Syn.shift j₁) (Syn.shift (j₁ + j₂)) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
        (cauchyTermVal f g (var 0) (Syn.shift (j₁ + j₂)) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))) := by
    ipra_enter [hi] with [hvalid₁, hks_eq] using [subst_valLT, subst_cauchyTermVal,
      subst_valFin, subst_valEq, subst_valAdd, subst_inst2, PTm.subst_succ, PTm.subst_mul,
      gvs_subst_up_shift, gvs_subst_up_shift']
    refine .impI ?_
    refine gvs_with_hyp0 fun hne => ?_
    have hopen := huniq_weight.allOpen.wk (ψ := lt (var 0) (succ (Syn.shift j₁ + Syn.shift j₂)))
    simp only [Syn.shift, PTm.subst_add] at hopen
    have hwt := ((Prf.andI hne hopen.wk).andE₂.impE hi.wk).impE hne
    exact valAdd_cancel_lt_right (valFin_isFin _ _) (valLT_congr (valEq_trans
      (gvs_valAdd_four_swap (inst2 f (Syn.shift j₁) (Syn.shift x))
        (valFin (Syn.shift j₁ * Syn.shift sNum) (Syn.shift sDen))
        (inst2 g (Syn.shift j₂) (Syn.shift y))
        (valFin (Syn.shift j₂ * Syn.shift sNum) (Syn.shift sDen)))
      (valAdd_congr (valEq_symm (valEq_of_eq hvalid₁.wk)) (valEq_symm hks_eq.wk))) (valEq_refl _) hwt)
  have hk_eq_h := hheq.impE hall_lt
  have hk_w := valAdd_congr hk_eq_h (valEq_refl (valFin ((j₁ + j₂) * sNum) sDen))
  have hrearr2 := valEq_trans (valAdd_congr (valEq_refl (valAdd (inst2 f j₁ x) (inst2 g j₂ y))) hks_eq)
    (gvs_valAdd_four_swap (inst2 f j₁ x) (inst2 g j₂ y) (valFin (j₁ * sNum) sDen) (valFin (j₂ * sNum) sDen))
  exact valEq_trans hk_w hrearr2

private theorem gauss_cauchy_uniq_at_min (f g : PTm 2) {m₁ m₂ : PTm n}
    (x y sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal f m₁ x sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal g m₂ y sNum sDen)) :
    let j₁ := gaussMinIdx f m₁ x sNum sDen
    let j₂ := gaussMinIdx g m₂ y sNum sDen
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift (j₁ + j₂))) ⟶
      neg (var 0 ≐ Syn.shift j₁) ⟶
      valLT (valAdd (gaussWeight f (Syn.shift j₁) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
              (gaussWeight g (Syn.shift j₂) (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen)))
        (valAdd (cauchyTermVal f g (var 0) (Syn.shift (j₁ + j₂)) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
          (valFin (Syn.shift (j₁ + j₂) * Syn.shift sNum) (Syn.shift sDen)))) := by
  intro j₁ j₂
  have hm₁ := gaussVal_one_le_of_isFin f x sNum sDen hfin_f
  have hm₂ := gaussVal_one_le_of_isFin g y sNum sDen hfin_g
  ipra_enter [hi] with [hd, hfin_f, hfin_g, hm₁, hm₂]
      using [subst_valLT, subst_valAdd, subst_gaussWeight, subst_cauchyTermVal,
        subst_valFin, PTm.subst_mul, PTm.subst_add, subst_gaussMinIdx,
        gvs_subst_up_shift, gvs_subst_up_shift']
  refine .impI ?_
  refine gvs_with_hyp0 fun hne => ?_
  let k := Syn.shift j₁ + Syn.shift j₂
  have hd_w := (Prf.andI hne hd.wk).andE₂
  have hfin_f_w := (Prf.andI hne hfin_f.wk).andE₂
  have hfin_g_w := (Prf.andI hne hfin_g.wk).andE₂
  have hm₁_w := (Prf.andI hne hm₁.wk).andE₂
  have hm₂_w := (Prf.andI hne hm₂.wk).andE₂
  ipra_cases (zero_or_succ (cauchyMask (var 0) k (Syn.shift m₁) (Syn.shift m₂))) as [hm0, hms]
      with [hne, hd_w, hfin_f_w, hfin_g_w, hm₁_w, hm₂_w]
  · ipra_obtain ⟨hik, ⟨ham₁, ham₂⟩⟩ := cauchyMask_elim hm0
    have hvalid := cauchyTermVal_valid f g (Syn.shift x) (Syn.shift y) hik ham₁ ham₂
    have hk_eq := eq_add_of_le hik
    have hks_eq := gvs_valFin_split_eq (Syn.shift sNum) (Syn.shift sDen) hd_w hk_eq
    have hrearr := valEq_trans (valAdd_congr (valEq_of_eq hvalid) hks_eq)
      (gvs_valAdd_four_swap (inst2 f (var 0) (Syn.shift x))
        (inst2 g (monus k (var 0)) (Syn.shift y))
        (valFin (var 0 * Syn.shift sNum) (Syn.shift sDen))
        (valFin (monus k (var 0) * Syn.shift sNum) (Syn.shift sDen)))
    have hl_eq : _ ⊢[PRAAx] valEq
        (valAdd (gaussVal f (Syn.shift m₁) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
          (gaussVal g (Syn.shift m₂) (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen)))
        (valAdd (gaussWeight f (Syn.shift j₁) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
          (gaussWeight g (Syn.shift j₂) (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen))) :=
      gvs_cast_fm (by simp only [j₁, j₂, Syn.shift, subst_gaussMinIdx]) (valAdd_congr
        (gaussVal_eq_minIdx f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hm₁_w)
        (gaussVal_eq_minIdx g (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen) hm₂_w))
    ipra_cases (lt_or_le (var 0) (Syn.shift j₁)) as [hlt_a, hge_a]
        with [hne, hfin_f_w, hfin_g_w, hk_eq, hrearr, hl_eq, ham₁, ham₂]
    · have hlt_a' : _ ⊢[PRAAx] lt (var 0)
          (gaussMinIdx f (Syn.shift m₁) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen)) :=
        gvs_cast_fm (by simp only [j₁, Syn.shift, subst_gaussMinIdx]) hlt_a
      have hlt_w1 := gaussMinIdx_strict_before f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hlt_a'
      have hle_w2 := gaussVal_le_weight g (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen) ham₂
      exact valLT_congr hl_eq (valEq_symm hrearr) (valAdd_lt_add_of_le_left hfin_g_w hlt_w1 hle_w2)
    · ipra_cases (lt_or_eq_of_le hge_a) as [hgt_a, heq_a]
          with [hne, hfin_f_w, hk_eq, hrearr, hl_eq, ham₁, ham₂]
      · ipra_cases (lt_or_le (monus k (var 0)) (Syn.shift j₂)) as [hb_lt, hbg]
            with [hfin_f_w, hk_eq, hgt_a, hrearr, hl_eq, ham₁, ham₂]
        · have hle_w1 := gaussVal_le_weight f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) ham₁
          have hb_lt' : _ ⊢[PRAAx] lt (monus k (var 0))
              (gaussMinIdx g (Syn.shift m₂) (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen)) :=
            gvs_cast_fm (by simp only [j₂, Syn.shift, subst_gaussMinIdx]) hb_lt
          have hlt_w2 := gaussMinIdx_strict_before g (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen) hb_lt'
          exact valLT_congr hl_eq (valEq_symm hrearr) (valAdd_lt_add_of_le_right hfin_f_w hle_w1 hlt_w2)
        · have hsum_lt := gvs_add_lt_add_of_lt_of_le hgt_a hbg
          have hbot := lt_congr (.eqRefl k) hk_eq.eqSymm hsum_lt
          exact .botE _ (lt_irrefl k _ hbot)
      · exact .botE _ (hne.impE heq_a.eqSymm)
  · have hpos := Order.zero_lt_of_eq_succ hms
    have hinf := valIte_pos (valAdd (inst2 f (var 0) (Syn.shift x))
      (inst2 g (monus k (var 0)) (Syn.shift y))) (valInf : PTm _) hpos
    exact gvs_valLT_inf
      (gvs_cast_fm (by simp only [j₁, j₂, Syn.shift, subst_gaussMinIdx]) (valAdd_isFin
        (valIsFin_of_valLE_fin (gaussVal_eq_minIdx f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hm₁_w).andE₂ hfin_f_w)
        (valIsFin_of_valLE_fin (gaussVal_eq_minIdx g (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen) hm₂_w).andE₂ hfin_g_w)))
      (valAdd_inf_left _ (gvs_valIsInf_of_eq_inf hinf))

private theorem gauss_cauchy_uniq_at_max (f g : PTm 2) {m₁ m₂ : PTm n}
    (x y sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal f m₁ x sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal g m₂ y sNum sDen)) :
    let j₁ := gaussMaxIdx f m₁ x sNum sDen
    let j₂ := gaussMaxIdx g m₂ y sNum sDen
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift (j₁ + j₂))) ⟶
      neg (var 0 ≐ Syn.shift j₁) ⟶
      valLT (valAdd (gaussWeight f (Syn.shift j₁) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
              (gaussWeight g (Syn.shift j₂) (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen)))
        (valAdd (cauchyTermVal f g (var 0) (Syn.shift (j₁ + j₂)) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
          (valFin (Syn.shift (j₁ + j₂) * Syn.shift sNum) (Syn.shift sDen)))) := by
  intro j₁ j₂
  have hm₁ := gaussVal_one_le_of_isFin f x sNum sDen hfin_f
  have hm₂ := gaussVal_one_le_of_isFin g y sNum sDen hfin_g
  ipra_enter [hi] with [hd, hfin_f, hfin_g, hm₁, hm₂]
      using [subst_valLT, subst_valAdd, subst_gaussWeight, subst_cauchyTermVal,
        subst_valFin, PTm.subst_mul, PTm.subst_add, subst_gaussMaxIdx,
        gvs_subst_up_shift, gvs_subst_up_shift']
  refine .impI ?_
  refine gvs_with_hyp0 fun hne => ?_
  let k := Syn.shift j₁ + Syn.shift j₂
  have hd_w := (Prf.andI hne hd.wk).andE₂
  have hfin_f_w := (Prf.andI hne hfin_f.wk).andE₂
  have hfin_g_w := (Prf.andI hne hfin_g.wk).andE₂
  have hm₁_w := (Prf.andI hne hm₁.wk).andE₂
  have hm₂_w := (Prf.andI hne hm₂.wk).andE₂
  ipra_cases (zero_or_succ (cauchyMask (var 0) k (Syn.shift m₁) (Syn.shift m₂))) as [hm0, hms]
      with [hne, hd_w, hfin_f_w, hfin_g_w, hm₁_w, hm₂_w]
  · ipra_obtain ⟨hik, ⟨ham₁, ham₂⟩⟩ := cauchyMask_elim hm0
    have hvalid := cauchyTermVal_valid f g (Syn.shift x) (Syn.shift y) hik ham₁ ham₂
    have hk_eq := eq_add_of_le hik
    have hks_eq := gvs_valFin_split_eq (Syn.shift sNum) (Syn.shift sDen) hd_w hk_eq
    have hrearr := valEq_trans (valAdd_congr (valEq_of_eq hvalid) hks_eq)
      (gvs_valAdd_four_swap (inst2 f (var 0) (Syn.shift x))
        (inst2 g (monus k (var 0)) (Syn.shift y))
        (valFin (var 0 * Syn.shift sNum) (Syn.shift sDen))
        (valFin (monus k (var 0) * Syn.shift sNum) (Syn.shift sDen)))
    have hl_eq : _ ⊢[PRAAx] valEq
        (valAdd (gaussVal f (Syn.shift m₁) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
          (gaussVal g (Syn.shift m₂) (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen)))
        (valAdd (gaussWeight f (Syn.shift j₁) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
          (gaussWeight g (Syn.shift j₂) (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen))) :=
      gvs_cast_fm (by simp only [j₁, j₂, Syn.shift, subst_gaussMaxIdx]) (valAdd_congr
        (gaussVal_eq_maxIdx f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hm₁_w)
        (gaussVal_eq_maxIdx g (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen) hm₂_w))
    ipra_cases (lt_or_le (Syn.shift j₁) (var 0)) as [hgt_a, hle_a]
        with [hne, hfin_f_w, hfin_g_w, hk_eq, hrearr, hl_eq, ham₁, ham₂]
    · have hlt_w1 := gaussMaxIdx_strict_after f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen)
        (gvs_cast_fm (by simp only [j₁, Syn.shift, subst_gaussMaxIdx]) hgt_a) ham₁
      have hle_w2 := gaussVal_le_weight g (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen) ham₂
      exact valLT_congr hl_eq (valEq_symm hrearr) (valAdd_lt_add_of_le_left hfin_g_w hlt_w1 hle_w2)
    · ipra_cases (lt_or_eq_of_le hle_a) as [hlt_a, heq_a]
          with [hne, hfin_f_w, hk_eq, hrearr, hl_eq, ham₁, ham₂]
      · ipra_cases (lt_or_le (Syn.shift j₂) (monus k (var 0))) as [hb_gt, hbl]
            with [hfin_f_w, hk_eq, hlt_a, hrearr, hl_eq, ham₁, ham₂]
        · have hle_w1 := gaussVal_le_weight f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) ham₁
          have hlt_w2 := gaussMaxIdx_strict_after g (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen)
            (gvs_cast_fm (by simp only [j₂, Syn.shift, subst_gaussMaxIdx]) hb_gt) ham₂
          exact valLT_congr hl_eq (valEq_symm hrearr) (valAdd_lt_add_of_le_right hfin_f_w hle_w1 hlt_w2)
        · have hsum_lt := gvs_add_lt_add_of_lt_of_le hlt_a hbl
          have hbot := lt_congr hk_eq.eqSymm (.eqRefl k) hsum_lt
          exact .botE _ (lt_irrefl k _ hbot)
      · exact .botE _ (hne.impE heq_a)
  · have hpos := Order.zero_lt_of_eq_succ hms
    have hinf := valIte_pos (valAdd (inst2 f (var 0) (Syn.shift x))
      (inst2 g (monus k (var 0)) (Syn.shift y))) (valInf : PTm _) hpos
    exact gvs_valLT_inf
      (gvs_cast_fm (by simp only [j₁, j₂, Syn.shift, subst_gaussMaxIdx]) (valAdd_isFin
        (valIsFin_of_valLE_fin (gaussVal_eq_maxIdx f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hm₁_w).andE₂ hfin_f_w)
        (valIsFin_of_valLE_fin (gaussVal_eq_maxIdx g (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen) hm₂_w).andE₂ hfin_g_w)))
      (valAdd_inf_left _ (gvs_valIsInf_of_eq_inf hinf))

private theorem gauss_cauchy_sum_lt_pred {j₁ j₂ m₁ m₂ : PTm n}
    (hm₁ : Γ ⊢[PRAAx] le one m₁) (hm₂ : Γ ⊢[PRAAx] le one m₂)
    (hj₁ : Γ ⊢[PRAAx] lt j₁ m₁) (hj₂ : Γ ⊢[PRAAx] lt j₂ m₂) :
    Γ ⊢[PRAAx] lt (j₁ + j₂) (pred (m₁ + m₂)) := by
  have hp1 := gvs_le_pred_of_lt hj₁
  have hp2 := gvs_le_pred_of_lt hj₂
  have hsum_le := Common.add_le_add hp1 hp2
  have hm1s := Common.pos_of_one_le hm₁
  have hm2s := Common.pos_of_one_le hm₂
  have he1 : Γ ⊢[PRAAx] m₁ + m₂ ≐ succ (pred m₁ + succ (pred m₂)) :=
    (congrAdd hm1s hm2s).eqTrans (by ipra_ring)
  have he2 : Γ ⊢[PRAAx] pred (m₁ + m₂) ≐ pred m₁ + succ (pred m₂) :=
    (congrPred he1).eqTrans (pred_succ _)
  have he3 : Γ ⊢[PRAAx] pred m₁ + succ (pred m₂) ≐ succ (pred m₁ + pred m₂) := by ipra_ring
  have hsum_lt := lt_congr (.eqRefl _) (he2.eqTrans he3).eqSymm (gvs_lt_succ_self (pred m₁ + pred m₂))
  exact lt_of_le_of_lt hsum_le hsum_lt

private theorem gauss_cauchy_k_eq_at (f g h : PTm 2) {j₁ j₂ m m₁ m₂ : PTm n}
    (x y z sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hj₁ : Γ ⊢[PRAAx] lt j₁ m₁) (hj₂ : Γ ⊢[PRAAx] lt j₂ m₂)
    (hfin₁ : Γ ⊢[PRAAx] valIsFin (inst2 f j₁ x)) (hfin₂ : Γ ⊢[PRAAx] valIsFin (inst2 g j₂ y))
    (hk_lt : Γ ⊢[PRAAx] lt (j₁ + j₂) m)
    (huniq_weight : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift (j₁ + j₂))) ⟶
      neg (var 0 ≐ Syn.shift j₁) ⟶
      valLT (valAdd (gaussWeight f (Syn.shift j₁) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
              (gaussWeight g (Syn.shift j₂) (Syn.shift y) (Syn.shift sNum) (Syn.shift sDen)))
        (valAdd (cauchyTermVal f g (var 0) (Syn.shift (j₁ + j₂)) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
          (valFin (Syn.shift (j₁ + j₂) * Syn.shift sNum) (Syn.shift sDen)))))
    (huniq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (succ (var 1)) ⟶
        lt (var 0) (Syn.shift (Syn.shift m₁)) ⟶
        lt (monus (var 1) (var 0)) (Syn.shift (Syn.shift m₂)) ⟶
        (Fm.all (lt (var 0) (succ (var 2)) ⟶ neg (var 0 ≐ var 1) ⟶
          valLT (cauchyTermVal f g (var 1) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift (Syn.shift y))))
                (cauchyTermVal f g (var 0) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift (Syn.shift y)))))) ⟶
        valEq (inst2 h (var 1) (Syn.shift (Syn.shift z)))
          (valAdd (inst2 f (var 0) (Syn.shift (Syn.shift x)))
            (inst2 g (monus (var 1) (var 0)) (Syn.shift (Syn.shift y))))))) :
    Γ ⊢[PRAAx] valEq (gaussWeight h (j₁ + j₂) z sNum sDen)
      (valAdd (gaussWeight f j₁ x sNum sDen) (gaussWeight g j₂ y sNum sDen)) := by
  let k := j₁ + j₂
  have hinst : Γ ⊢[PRAAx] lt k m ⟶
      Fm.all (lt (var 0) (succ (Syn.shift k)) ⟶
        lt (var 0) (Syn.shift m₁) ⟶
        lt (monus (Syn.shift k) (var 0)) (Syn.shift m₂) ⟶
        (Fm.all (lt (var 0) (succ (Syn.shift (Syn.shift k))) ⟶ neg (var 0 ≐ var 1) ⟶
          valLT (cauchyTermVal f g (var 1) (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift m₂)) (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift y)))
                (cauchyTermVal f g (var 0) (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift m₁)) (Syn.shift (Syn.shift m₂)) (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift y))))) ⟶
        valEq (inst2 h (Syn.shift k) (Syn.shift z))
          (valAdd (inst2 f (var 0) (Syn.shift x))
            (inst2 g (monus (Syn.shift k) (var 0)) (Syn.shift y)))) := by
    simpa only [Fm.subst_imp, Fm.subst_all, subst_lt, PTm.subst_succ, gvs_subst_neg, Fm.subst_eq,
      subst_valLT, subst_valEq, subst_valAdd, subst_cauchyTermVal, subst_inst2, PTm.subst_monus,
      Syn.subst_var, Syn.inst_zero, gvs_up_zero, gvs_up_inst_one, gvs_up2_var1, gvs_up2_var2,
      gvs_subst_inst_shift, gvs_subst_up_shift, gvs_subst_up_shift', Syn.shift] using Prf.allE k huniq
  have hstep1 := hinst.impE hk_lt
  have hj₁_lt_k : Γ ⊢[PRAAx] lt j₁ (succ k) :=
    lt_of_le_of_lt (le_add_right j₁ j₂) (gvs_lt_succ_self k)
  have hinst2 : Γ ⊢[PRAAx] lt j₁ (succ k) ⟶ lt j₁ m₁ ⟶ lt (monus k j₁) m₂ ⟶
      (Fm.all (lt (var 0) (succ (Syn.shift k)) ⟶ neg (var 0 ≐ Syn.shift j₁) ⟶
        valLT (cauchyTermVal f g (Syn.shift j₁) (Syn.shift k) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
              (cauchyTermVal f g (var 0) (Syn.shift k) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y)))) ⟶
      valEq (inst2 h k z) (valAdd (inst2 f j₁ x) (inst2 g (monus k j₁) y)) := by
    simpa only [Fm.subst_imp, Fm.subst_all, subst_lt, PTm.subst_succ, gvs_subst_neg, Fm.subst_eq,
      subst_valLT, subst_valEq, subst_valAdd, subst_cauchyTermVal, subst_inst2, PTm.subst_monus,
      Syn.subst_var, Syn.inst_zero, gvs_up_zero, gvs_up_inst_one, gvs_subst_inst_shift,
      gvs_subst_up_shift, gvs_subst_up_shift', Syn.shift] using Prf.allE j₁ hstep1
  have hj₂_sub : Γ ⊢[PRAAx] monus k j₁ ≐ j₂ :=
    (congrMonus (add_comm j₁ j₂) (.eqRefl j₁)).eqTrans (add_monus j₂ j₁)
  have hj₂_lt' : Γ ⊢[PRAAx] lt (monus k j₁) m₂ := lt_congr hj₂_sub.eqSymm (.eqRefl m₂) hj₂
  have hstep2 := ((hinst2.impE hj₁_lt_k).impE hj₁).impE hj₂_lt'
  have hstep2' : Γ ⊢[PRAAx]
      (Fm.all (lt (var 0) (succ (Syn.shift k)) ⟶ neg (var 0 ≐ Syn.shift j₁) ⟶
        valLT (cauchyTermVal f g (Syn.shift j₁) (Syn.shift k) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
              (cauchyTermVal f g (var 0) (Syn.shift k) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y)))) ⟶
      valEq (inst2 h k z) (valAdd (inst2 f j₁ x) (inst2 g j₂ y)) := by
    have hgb := congrInst2 g hj₂_sub (.eqRefl y)
    refine .impI ?_
    refine gvs_with_hyp0 fun hall_lt => ?_
    exact valEq_trans (hstep2.wk.impE hall_lt) (valAdd_congr (valEq_refl _) (valEq_of_eq hgb.wk))
  exact gauss_cauchy_eq_at_pair f g h x y z sNum sDen hd hj₁ hj₂ hfin₁ hfin₂ huniq_weight hstep2'

/-- Ultrametric Gauss's Lemma: given coefficient convolution lower bounds `cauchyMin ≤ h`
and exact evaluation whenever a unique valid term strictly minimizes `cauchyTermVal`,
the Gauss valuation of `h` equals `gaussVal f + gaussVal g`, and the extremal
Newton indices and segment length are additive. -/
theorem gaussVal_cauchy_eq (f g h : PTm 2) {m m₁ m₂ : PTm n}
    (x y z sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal f m₁ x sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal g m₂ y sNum sDen))
    (hm_ge : Γ ⊢[PRAAx] le (pred (m₁ + m₂)) m)
    (hge : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (cauchyMin f g (var 0) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
        (inst2 h (var 0) (Syn.shift z))))
    (huniq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (succ (var 1)) ⟶
        lt (var 0) (Syn.shift (Syn.shift m₁)) ⟶
        lt (monus (var 1) (var 0)) (Syn.shift (Syn.shift m₂)) ⟶
        (Fm.all (lt (var 0) (succ (var 2)) ⟶ neg (var 0 ≐ var 1) ⟶
          valLT (cauchyTermVal f g (var 1) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift (Syn.shift y))))
                (cauchyTermVal f g (var 0) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift (Syn.shift y)))))) ⟶
        valEq (inst2 h (var 1) (Syn.shift (Syn.shift z)))
          (valAdd (inst2 f (var 0) (Syn.shift (Syn.shift x)))
            (inst2 g (monus (var 1) (var 0)) (Syn.shift (Syn.shift y))))))) :
    Γ ⊢[PRAAx] valEq (gaussVal h m z sNum sDen)
      (valAdd (gaussVal f m₁ x sNum sDen) (gaussVal g m₂ y sNum sDen)) := by
  have hm₁ := gaussVal_one_le_of_isFin f x sNum sDen hfin_f
  have hm₂ := gaussVal_one_le_of_isFin g y sNum sDen hfin_g
  have hj₁ := gaussMinIdx_lt f x sNum sDen hm₁
  have hj₂ := gaussMinIdx_lt g y sNum sDen hm₂
  have hk_lt := lt_of_lt_of_le (gauss_cauchy_sum_lt_pred hm₁ hm₂ hj₁ hj₂) hm_ge
  have hk_eq := gauss_cauchy_k_eq_at f g h x y z sNum sDen hd hj₁ hj₂
    (gaussMinIdx_isFin_of_val_isFin f x sNum sDen hfin_f)
    (gaussMinIdx_isFin_of_val_isFin g y sNum sDen hfin_g)
    hk_lt (gauss_cauchy_uniq_at_min f g x y sNum sDen hd hfin_f hfin_g) huniq
  have hge_all : Γ ⊢[PRAAx] valLE (valAdd (gaussVal f m₁ x sNum sDen) (gaussVal g m₂ y sNum sDen))
      (gaussVal h m z sNum sDen) := by
    refine gaussVal_ge h z sNum sDen ?_
    ipra_enter [hi] with [hd] using [subst_valLE, subst_gaussVal, subst_gaussWeight,
      subst_cauchyMin, subst_inst2, gvs_subst_up_shift]
    exact gaussVal_cauchy_ge f g h (Syn.shift x) (Syn.shift y) (Syn.shift z)
      (Syn.shift sNum) (Syn.shift sDen) hd (hge.allOpen.wk.impE hi)
  have hle_k := valLE_trans (gaussVal_le_weight h z sNum sDen hk_lt)
    (valLE_trans hk_eq.andE₁
      (valAdd_congr (valEq_symm (gaussVal_eq_minIdx f x sNum sDen hm₁))
        (valEq_symm (gaussVal_eq_minIdx g y sNum sDen hm₂))).andE₁)
  exact .andI hle_k hge_all

theorem gaussMinIdx_cauchy_add (f g h : PTm 2) {m m₁ m₂ : PTm n}
    (x y z sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal f m₁ x sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal g m₂ y sNum sDen))
    (hm_ge : Γ ⊢[PRAAx] le (pred (m₁ + m₂)) m)
    (hge : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (cauchyMin f g (var 0) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
        (inst2 h (var 0) (Syn.shift z))))
    (huniq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (succ (var 1)) ⟶
        lt (var 0) (Syn.shift (Syn.shift m₁)) ⟶
        lt (monus (var 1) (var 0)) (Syn.shift (Syn.shift m₂)) ⟶
        (Fm.all (lt (var 0) (succ (var 2)) ⟶ neg (var 0 ≐ var 1) ⟶
          valLT (cauchyTermVal f g (var 1) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift (Syn.shift y))))
                (cauchyTermVal f g (var 0) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift (Syn.shift y)))))) ⟶
        valEq (inst2 h (var 1) (Syn.shift (Syn.shift z)))
          (valAdd (inst2 f (var 0) (Syn.shift (Syn.shift x)))
            (inst2 g (monus (var 1) (var 0)) (Syn.shift (Syn.shift y))))))) :
    Γ ⊢[PRAAx] gaussMinIdx h m z sNum sDen ≐
      gaussMinIdx f m₁ x sNum sDen + gaussMinIdx g m₂ y sNum sDen := by
  have hm₁ := gaussVal_one_le_of_isFin f x sNum sDen hfin_f
  have hm₂ := gaussVal_one_le_of_isFin g y sNum sDen hfin_g
  have hval := gaussVal_cauchy_eq f g h x y z sNum sDen hd hfin_f hfin_g hm_ge hge huniq
  let j₁ := gaussMinIdx f m₁ x sNum sDen
  let j₂ := gaussMinIdx g m₂ y sNum sDen
  let kmin := j₁ + j₂
  have hj₁ := gaussMinIdx_lt f x sNum sDen hm₁
  have hj₂ := gaussMinIdx_lt g y sNum sDen hm₂
  have hk_lt := lt_of_lt_of_le (gauss_cauchy_sum_lt_pred hm₁ hm₂ hj₁ hj₂) hm_ge
  have hk_eq := gauss_cauchy_k_eq_at f g h x y z sNum sDen hd hj₁ hj₂
    (gaussMinIdx_isFin_of_val_isFin f x sNum sDen hfin_f)
    (gaussMinIdx_isFin_of_val_isFin g y sNum sDen hfin_g)
    hk_lt (gauss_cauchy_uniq_at_min f g x y sNum sDen hd hfin_f hfin_g) huniq
  have hmin_eq := valAdd_congr (valEq_symm (gaussVal_eq_minIdx f x sNum sDen hm₁))
    (valEq_symm (gaussVal_eq_minIdx g y sNum sDen hm₂))
  have hk_min := valLE_trans hk_eq.andE₁ (valLE_trans hmin_eq.andE₁ hval.andE₂)
  refine gaussMinIdx_unique h z sNum sDen hk_lt hk_min ?_
  ipra_enter [hi] with [hd, hfin_f, hfin_g, hk_lt, hk_min, hval]
      using [subst_valLT, subst_gaussWeight, subst_gaussMinIdx, subst_gaussVal,
        subst_valAdd, subst_cauchyMin, subst_inst2, PTm.subst_add,
        gvs_subst_up_shift, gvs_subst_up_shift']
  have hi_m := gvs_lt_trans hi hk_lt
  have hst := gaussVal_cauchy_strict_before f g h (Syn.shift x) (Syn.shift y) (Syn.shift z)
    (Syn.shift sNum) (Syn.shift sDen) hd hfin_f hfin_g hi (hge.allOpen.wk.impE hi_m)
  exact valLT_of_le_of_lt hk_min (valLT_congr (valEq_symm hval) (valEq_refl _) hst)

theorem gaussMaxIdx_cauchy_add (f g h : PTm 2) {m m₁ m₂ : PTm n}
    (x y z sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal f m₁ x sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal g m₂ y sNum sDen))
    (hm_ge : Γ ⊢[PRAAx] le (pred (m₁ + m₂)) m)
    (hge : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (cauchyMin f g (var 0) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
        (inst2 h (var 0) (Syn.shift z))))
    (huniq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (succ (var 1)) ⟶
        lt (var 0) (Syn.shift (Syn.shift m₁)) ⟶
        lt (monus (var 1) (var 0)) (Syn.shift (Syn.shift m₂)) ⟶
        (Fm.all (lt (var 0) (succ (var 2)) ⟶ neg (var 0 ≐ var 1) ⟶
          valLT (cauchyTermVal f g (var 1) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift (Syn.shift y))))
                (cauchyTermVal f g (var 0) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift (Syn.shift y)))))) ⟶
        valEq (inst2 h (var 1) (Syn.shift (Syn.shift z)))
          (valAdd (inst2 f (var 0) (Syn.shift (Syn.shift x)))
            (inst2 g (monus (var 1) (var 0)) (Syn.shift (Syn.shift y))))))) :
    Γ ⊢[PRAAx] gaussMaxIdx h m z sNum sDen ≐
      gaussMaxIdx f m₁ x sNum sDen + gaussMaxIdx g m₂ y sNum sDen := by
  have hm₁ := gaussVal_one_le_of_isFin f x sNum sDen hfin_f
  have hm₂ := gaussVal_one_le_of_isFin g y sNum sDen hfin_g
  have hval := gaussVal_cauchy_eq f g h x y z sNum sDen hd hfin_f hfin_g hm_ge hge huniq
  let j₁ := gaussMaxIdx f m₁ x sNum sDen
  let j₂ := gaussMaxIdx g m₂ y sNum sDen
  let kmax := j₁ + j₂
  have hj₁ := gaussMaxIdx_lt f x sNum sDen hm₁
  have hj₂ := gaussMaxIdx_lt g y sNum sDen hm₂
  have hk_lt := lt_of_lt_of_le (gauss_cauchy_sum_lt_pred hm₁ hm₂ hj₁ hj₂) hm_ge
  have hk_eq := gauss_cauchy_k_eq_at f g h x y z sNum sDen hd hj₁ hj₂
    (gaussMaxIdx_isFin_of_val_isFin f x sNum sDen hfin_f)
    (gaussMaxIdx_isFin_of_val_isFin g y sNum sDen hfin_g)
    hk_lt (gauss_cauchy_uniq_at_max f g x y sNum sDen hd hfin_f hfin_g) huniq
  have hmax_eq := valAdd_congr (valEq_symm (gaussVal_eq_maxIdx f x sNum sDen hm₁))
    (valEq_symm (gaussVal_eq_maxIdx g y sNum sDen hm₂))
  have hk_min := valLE_trans hk_eq.andE₁ (valLE_trans hmax_eq.andE₁ hval.andE₂)
  refine gaussMaxIdx_unique h z sNum sDen hk_lt hk_min ?_
  ipra_enter [hgt] with [hd, hfin_f, hfin_g, hk_min, hval]
      using [subst_valLT, subst_gaussWeight, subst_gaussMaxIdx, subst_gaussVal,
        subst_valAdd, subst_cauchyMin, subst_inst2, PTm.subst_add,
        gvs_subst_up_shift, gvs_subst_up_shift']
  refine .impI ?_
  refine gvs_with_hyp0 fun hgt_m => ?_
  have hst := gaussVal_cauchy_strict_after f g h (Syn.shift x) (Syn.shift y) (Syn.shift z)
    (Syn.shift sNum) (Syn.shift sDen) hd.wk hfin_f.wk hfin_g.wk hgt.wk (hge.allOpen.wk.wk.impE hgt_m)
  exact valLT_of_le_of_lt hk_min.wk (valLT_congr (valEq_symm hval.wk) (valEq_refl _) hst)

theorem gaussSegLen_cauchy_add (f g h : PTm 2) {m m₁ m₂ : PTm n}
    (x y z sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal f m₁ x sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal g m₂ y sNum sDen))
    (hm_ge : Γ ⊢[PRAAx] le (pred (m₁ + m₂)) m)
    (hge : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (cauchyMin f g (var 0) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y))
        (inst2 h (var 0) (Syn.shift z))))
    (huniq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (succ (var 1)) ⟶
        lt (var 0) (Syn.shift (Syn.shift m₁)) ⟶
        lt (monus (var 1) (var 0)) (Syn.shift (Syn.shift m₂)) ⟶
        (Fm.all (lt (var 0) (succ (var 2)) ⟶ neg (var 0 ≐ var 1) ⟶
          valLT (cauchyTermVal f g (var 1) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift (Syn.shift y))))
                (cauchyTermVal f g (var 0) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift (Syn.shift y)))))) ⟶
        valEq (inst2 h (var 1) (Syn.shift (Syn.shift z)))
          (valAdd (inst2 f (var 0) (Syn.shift (Syn.shift x)))
            (inst2 g (monus (var 1) (var 0)) (Syn.shift (Syn.shift y))))))) :
    Γ ⊢[PRAAx] gaussSegLen h m z sNum sDen ≐
      gaussSegLen f m₁ x sNum sDen + gaussSegLen g m₂ y sNum sDen := by
  have hmin := gaussMinIdx_cauchy_add f g h x y z sNum sDen hd hfin_f hfin_g hm_ge hge huniq
  have hmax := gaussMaxIdx_cauchy_add f g h x y z sNum sDen hd hfin_f hfin_g hm_ge hge huniq
  have hf_le := gaussMinIdx_le_gaussMaxIdx (Γ := Γ) f m₁ x sNum sDen
  have hg_le := gaussMinIdx_le_gaussMaxIdx (Γ := Γ) g m₂ y sNum sDen
  have hf_eq := eq_add_of_le hf_le
  have hg_eq := eq_add_of_le hg_le
  have hsum : Γ ⊢[PRAAx] gaussMaxIdx h m z sNum sDen ≐
      gaussMinIdx h m z sNum sDen + (gaussSegLen f m₁ x sNum sDen + gaussSegLen g m₂ y sNum sDen) := by
    have hs1 := hmax.eqTrans (congrAdd hf_eq hg_eq)
    have hs2 : Γ ⊢[PRAAx] (gaussMinIdx f m₁ x sNum sDen + gaussSegLen f m₁ x sNum sDen) +
          (gaussMinIdx g m₂ y sNum sDen + gaussSegLen g m₂ y sNum sDen) ≐
        (gaussMinIdx f m₁ x sNum sDen + gaussMinIdx g m₂ y sNum sDen) +
          (gaussSegLen f m₁ x sNum sDen + gaussSegLen g m₂ y sNum sDen) := by
      ipra_ring
    exact (hs1.eqTrans hs2).eqTrans (congrAdd hmin.eqSymm (.eqRefl _))
  unfold gaussSegLen
  have hs3 := (congrMonus hsum (.eqRefl (gaussMinIdx h m z sNum sDen))).eqTrans
    (congrMonus (add_comm _ _) (.eqRefl _))
  exact hs3.eqTrans (add_monus _ _)

/-- Closed `PTm 2` body for a linear polynomial `c₀ + c₁ X` encoded as `pairT c₀ c₁`. -/
def gaussLinearBody : PTm 2 :=
  valIte (var 0) (fstT (var 1)) (sndT (var 1))

theorem gaussLinearBody_eval_zero (c₀ c₁ : PTm n) :
    Γ ⊢[PRAAx] inst2 gaussLinearBody zero (pairT c₀ c₁) ≐ c₀ := by
  change Γ ⊢[PRAAx] Syn.subst ![zero, pairT c₀ c₁] gaussLinearBody ≐ c₀
  rw [gaussLinearBody]
  simp only [subst_valIte, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, subst_fstT, subst_sndT]
  exact (valIte_zero _ _ (.eqRefl zero)).eqTrans (fst_pair c₀ c₁)

theorem gaussLinearBody_eval_one (c₀ c₁ : PTm n) :
    Γ ⊢[PRAAx] inst2 gaussLinearBody one (pairT c₀ c₁) ≐ c₁ := by
  change Γ ⊢[PRAAx] Syn.subst ![one, pairT c₀ c₁] gaussLinearBody ≐ c₁
  rw [gaussLinearBody]
  simp only [subst_valIte, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, subst_fstT, subst_sndT]
  exact (valIte_pos _ _ (le_refl one)).eqTrans (snd_pair c₀ c₁)

theorem gaussVal_linear (c₀ c₁ sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen) :
    Γ ⊢[PRAAx] valEq (gaussVal gaussLinearBody two (pairT c₀ c₁) sNum sDen)
      (valMin c₀ (valAdd c₁ (valFin sNum sDen))) := by
  have hz_lt : Γ ⊢[PRAAx] lt zero two := gvs_lt_trans (gvs_lt_succ_self zero) (gvs_lt_succ_self one)
  have ho_lt : Γ ⊢[PRAAx] lt one two := gvs_lt_succ_self one
  have hw0 : Γ ⊢[PRAAx] valEq (gaussWeight gaussLinearBody zero (pairT c₀ c₁) sNum sDen) c₀ := by
    have he := valEq_of_eq (Γ := Γ) (gaussLinearBody_eval_zero c₀ c₁)
    have h0 := congrValFin (Γ := Γ) (zero_mul sNum) (.eqRefl sDen)
    have hf0 := valEq_trans (valEq_of_eq h0) (valEq_valFin zero sDen zero one hd (le_refl one) (by ipra_ring))
    exact valEq_trans (valAdd_congr he hf0) (valAdd_zero_right c₀)
  have hw1 : Γ ⊢[PRAAx] valEq (gaussWeight gaussLinearBody one (pairT c₀ c₁) sNum sDen)
      (valAdd c₁ (valFin sNum sDen)) := by
    have he := valEq_of_eq (Γ := Γ) (gaussLinearBody_eval_one c₀ c₁)
    have h1 := congrValFin (Γ := Γ) (one_mul sNum) (.eqRefl sDen)
    exact valAdd_congr he (valEq_of_eq h1)
  have hl1 := valLE_congr (valEq_refl _) hw0 (gaussVal_le_weight gaussLinearBody (pairT c₀ c₁) sNum sDen hz_lt)
  have hl2 := valLE_congr (valEq_refl _) hw1 (gaussVal_le_weight gaussLinearBody (pairT c₀ c₁) sNum sDen ho_lt)
  refine .andI (valLE_min hl1 hl2) ?_
  refine gaussVal_ge gaussLinearBody (pairT c₀ c₁) sNum sDen ?_
  ipra_enter [hi] with [hw0, hw1] using [subst_valLE, subst_valMin, subst_valAdd,
    subst_gaussWeight, gvs_subst_up_shift]
  ipra_cases (zero_or_succ (var 0)) as [hi0, his] with [hi, hw0, hw1]
  · have hcong := gaussWeight_congr gaussLinearBody hi0
      (.eqRefl (pairT (Syn.shift c₀) (Syn.shift c₁))) (.eqRefl (Syn.shift sNum)) (.eqRefl (Syn.shift sDen))
    exact valLE_congr (valEq_refl _) (valEq_symm (valEq_trans (valEq_of_eq hcong) hw0))
      (valMin_le_left _ _)
  · have hi1 := le_antisymm (Order.le_of_lt_succ hi) (Order.zero_lt_of_eq_succ his)
    have hcong := gaussWeight_congr gaussLinearBody hi1
      (.eqRefl (pairT (Syn.shift c₀) (Syn.shift c₁))) (.eqRefl (Syn.shift sNum)) (.eqRefl (Syn.shift sDen))
    exact valLE_congr (valEq_refl _) (valEq_symm (valEq_trans (valEq_of_eq hcong) hw1))
      (valMin_le_right _ _)

theorem gaussMinIdx_linear_zero (c₀ c₁ sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (h : Γ ⊢[PRAAx] valLE c₀ (valAdd c₁ (valFin sNum sDen))) :
    Γ ⊢[PRAAx] gaussMinIdx gaussLinearBody two (pairT c₀ c₁) sNum sDen ≐ zero := by
  have hval := gaussVal_linear c₀ c₁ sNum sDen hd
  have h0 := congrValFin (Γ := Γ) (zero_mul sNum) (.eqRefl sDen)
  have hf0 := valEq_trans (valEq_of_eq h0) (valEq_valFin zero sDen zero one hd (le_refl one) (by ipra_ring))
  have hw0 := valEq_trans (valAdd_congr (valEq_of_eq (gaussLinearBody_eval_zero c₀ c₁)) hf0) (valAdd_zero_right c₀)
  have hle_val := valLE_congr (valEq_symm hw0) (valEq_symm (valEq_trans hval (valEq_of_eq (valMin_eq_left h)))) (valLE_refl c₀)
  refine gaussMinIdx_unique gaussLinearBody (pairT c₀ c₁) sNum sDen
    (gvs_lt_trans (gvs_lt_succ_self zero) (gvs_lt_succ_self one)) hle_val ?_
  ipra_enter [hi] using [subst_valLT, gvs_subst_up_shift]
  exact lt_zero_absurd _ hi

theorem gaussMinIdx_linear_one (c₀ c₁ sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (h : Γ ⊢[PRAAx] valLT (valAdd c₁ (valFin sNum sDen)) c₀) :
    Γ ⊢[PRAAx] gaussMinIdx gaussLinearBody two (pairT c₀ c₁) sNum sDen ≐ one := by
  have hval := gaussVal_linear c₀ c₁ sNum sDen hd
  have h1 := congrValFin (Γ := Γ) (one_mul sNum) (.eqRefl sDen)
  have hw1 := valAdd_congr (valEq_of_eq (gaussLinearBody_eval_one c₀ c₁)) (valEq_of_eq h1)
  have h0 := congrValFin (Γ := Γ) (zero_mul sNum) (.eqRefl sDen)
  have hf0 := valEq_trans (valEq_of_eq h0) (valEq_valFin zero sDen zero one hd (le_refl one) (by ipra_ring))
  have hw0 := valEq_trans (valAdd_congr (valEq_of_eq (gaussLinearBody_eval_zero c₀ c₁)) hf0) (valAdd_zero_right c₀)
  have hle_val := valLE_congr (valEq_symm hw1) (valEq_symm (valEq_trans hval (valEq_of_eq (valMin_eq_right h)))) (valLE_refl _)
  refine gaussMinIdx_unique gaussLinearBody (pairT c₀ c₁) sNum sDen (gvs_lt_succ_self one) hle_val ?_
  ipra_enter [hi] with [h, hw1, hw0] using [subst_valLT, subst_gaussWeight, subst_pairT,
    gvs_subst_up_shift, gvs_subst_up_shift']
  have hi0 := le_antisymm (Order.le_of_lt_succ hi) (zero_le (var 0))
  have hcong := gaussWeight_congr gaussLinearBody hi0
    (.eqRefl (pairT (Syn.shift c₀) (Syn.shift c₁))) (.eqRefl (Syn.shift sNum)) (.eqRefl (Syn.shift sDen))
  exact valLT_congr (valEq_symm hw1) (valEq_trans (valEq_symm hw0) (valEq_of_eq hcong.eqSymm)) h

theorem gaussMaxIdx_linear_zero (c₀ c₁ sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (h : Γ ⊢[PRAAx] valLT c₀ (valAdd c₁ (valFin sNum sDen))) :
    Γ ⊢[PRAAx] gaussMaxIdx gaussLinearBody two (pairT c₀ c₁) sNum sDen ≐ zero := by
  have hval := gaussVal_linear c₀ c₁ sNum sDen hd
  have h1 := congrValFin (Γ := Γ) (one_mul sNum) (.eqRefl sDen)
  have hw1 := valAdd_congr (valEq_of_eq (gaussLinearBody_eval_one c₀ c₁)) (valEq_of_eq h1)
  have h0 := congrValFin (Γ := Γ) (zero_mul sNum) (.eqRefl sDen)
  have hf0 := valEq_trans (valEq_of_eq h0) (valEq_valFin zero sDen zero one hd (le_refl one) (by ipra_ring))
  have hw0 := valEq_trans (valAdd_congr (valEq_of_eq (gaussLinearBody_eval_zero c₀ c₁)) hf0) (valAdd_zero_right c₀)
  have hle_val := valLE_congr (valEq_symm hw0)
    (valEq_symm (valEq_trans hval (valEq_of_eq (valMin_eq_left (valLE_of_valLT h))))) (valLE_refl c₀)
  refine gaussMaxIdx_unique gaussLinearBody (pairT c₀ c₁) sNum sDen
    (gvs_lt_trans (gvs_lt_succ_self zero) (gvs_lt_succ_self one)) hle_val ?_
  ipra_enter [hgt] with [h, hw0, hw1] using [subst_valLT, subst_gaussWeight, subst_pairT,
    gvs_subst_up_shift, gvs_subst_up_shift']
  refine .impI ?_
  refine gvs_with_hyp0 fun hlt_2 => ?_
  have hi1 := le_antisymm (Order.le_of_lt_succ hlt_2) hgt.wk
  have hcong := gaussWeight_congr gaussLinearBody hi1
    (.eqRefl (pairT (Syn.shift c₀) (Syn.shift c₁))) (.eqRefl (Syn.shift sNum)) (.eqRefl (Syn.shift sDen))
  exact valLT_congr (valEq_symm hw0.wk) (valEq_trans (valEq_symm hw1.wk) (valEq_of_eq hcong.eqSymm)) h.wk

theorem gaussMaxIdx_linear_one (c₀ c₁ sNum sDen : PTm n) (hd : Γ ⊢[PRAAx] le one sDen)
    (h : Γ ⊢[PRAAx] valLE (valAdd c₁ (valFin sNum sDen)) c₀) :
    Γ ⊢[PRAAx] gaussMaxIdx gaussLinearBody two (pairT c₀ c₁) sNum sDen ≐ one := by
  have hval := gaussVal_linear c₀ c₁ sNum sDen hd
  have h1 := congrValFin (Γ := Γ) (one_mul sNum) (.eqRefl sDen)
  have hw1 := valAdd_congr (valEq_of_eq (gaussLinearBody_eval_one c₀ c₁)) (valEq_of_eq h1)
  have hle_val := valLE_congr (valEq_symm hw1) (valEq_symm (valEq_trans hval (valMin_valEq_right h))) (valLE_refl _)
  refine gaussMaxIdx_unique gaussLinearBody (pairT c₀ c₁) sNum sDen (gvs_lt_succ_self one) hle_val ?_
  ipra_enter [hgt] using [subst_valLT, gvs_subst_up_shift]
  refine .impI ?_
  refine gvs_with_hyp0 fun hlt_2 => ?_
  exact .botE _ (lt_irrefl one _ (lt_of_lt_of_le hgt.wk (Order.le_of_lt_succ hlt_2)))

/-! ## Section 4: Specialization, Newton Root-Slope Theorem & Averaging Bounds -/

theorem gauss_specialize_ge (f term : PTm 2) {m : PTm n}
    (x z evalVal sNum sDen : PTm n)
    (hterms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (gaussWeight f (var 0) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))
        (inst2 term (var 0) (Syn.shift z))))
    (hsum : Γ ⊢[PRAAx] valLE (valMinOver term m z) evalVal) :
    Γ ⊢[PRAAx] valLE (gaussVal f m x sNum sDen) evalVal := by
  have hmin_le : Γ ⊢[PRAAx] valLE (gaussVal f m x sNum sDen) (valMinOver term m z) := by
    refine valMinOver_ge term z ?_
    ipra_enter [hi] using [subst_valLE, subst_gaussVal, subst_inst2, gvs_subst_up_shift]
    exact valLE_trans
      (gaussVal_le_weight f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hi)
      (hterms.allOpen.wk.impE hi)
  exact valLE_trans hmin_le hsum

theorem gauss_specialize_eq_of_unique (f term : PTm 2) {j m : PTm n}
    (x z evalVal sNum sDen : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m)
    (hmin_j : Γ ⊢[PRAAx] valEq (inst2 term j z) (gaussVal f m x sNum sDen))
    (huniq_eval : Γ ⊢[PRAAx] valEq evalVal (inst2 term j z)) :
    Γ ⊢[PRAAx] valEq evalVal (gaussVal f m x sNum sDen) := by
  have _ := hj
  exact valEq_trans huniq_eval hmin_j

/-- Newton Root-Slope Theorem: if `evalVal = ∞` (vanishing specialization) while
`gaussVal` is finite, and every term equals `gaussWeight` with unique-minimum
ultrametric equality, then `gaussMinIdx ≠ gaussMaxIdx` and `1 ≤ gaussSegLen`. -/
theorem gauss_root_implies_slope_break (f term : PTm 2) {m : PTm n}
    (x z evalVal sNum sDen : PTm n)
    (hvanish : Γ ⊢[PRAAx] valIsInf evalVal)
    (hfin : Γ ⊢[PRAAx] valIsFin (gaussVal f m x sNum sDen))
    (hterms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valEq (inst2 term (var 0) (Syn.shift z))
        (gaussWeight f (var 0) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen))))
    (huniq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      (Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶ neg (var 0 ≐ var 1) ⟶
        valLT (inst2 term (var 1) (Syn.shift (Syn.shift z)))
              (inst2 term (var 0) (Syn.shift (Syn.shift z))))) ⟶
      valEq (Syn.shift evalVal) (inst2 term (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] le one (gaussSegLen f m x sNum sDen) := by
  have hm := gaussVal_one_le_of_isFin f x sNum sDen hfin
  ipra_cases (zero_or_succ (gaussSegLen f m x sNum sDen)) as [hlen0, hlens]
      with [hvanish, hfin, hterms, huniq, hm]
  · let j := gaussMinIdx f m x sNum sDen
    have hj_lt := gaussMinIdx_lt f x sNum sDen hm
    have hidx_eq : ((gaussSegLen f m x sNum sDen ≐ zero) :: Γ) ⊢[PRAAx]
        j ≐ gaussMaxIdx f m x sNum sDen :=
      (gaussSegLen_eq_zero_iff f m x sNum sDen).andE₁.impE Prf.hyp0
    have hj_eq_outer : ((gaussSegLen f m x sNum sDen ≐ zero) :: Γ) ⊢[PRAAx]
        valEq (inst2 term j z) (gaussVal f m x sNum sDen) := by
      have hinst_j : ((gaussSegLen f m x sNum sDen ≐ zero) :: Γ) ⊢[PRAAx]
          lt j m ⟶ valEq (inst2 term j z) (gaussWeight f j x sNum sDen) := by
        simpa only [Fm.subst_imp, subst_lt, subst_valEq, subst_inst2, subst_gaussWeight,
          Syn.subst_var, Syn.inst_zero, gvs_subst_inst_shift, Syn.shift] using Prf.allE j hterms
      exact valEq_trans (hinst_j.impE hj_lt) (valEq_symm (gaussVal_eq_minIdx f x sNum sDen hm))
    have hall_strict : ((gaussSegLen f m x sNum sDen ≐ zero) :: Γ) ⊢[PRAAx]
        Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
          valLT (inst2 term (Syn.shift j) (Syn.shift z)) (inst2 term (var 0) (Syn.shift z))) := by
      ipra_enter [hi] with [hm, hidx_eq, hj_eq_outer] using [subst_valLT, subst_inst2,
        subst_gaussMinIdx, subst_gaussVal, subst_valAdd, gvs_subst_up_shift, gvs_subst_up_shift']
      have hopen := hterms.allOpen.wk (ψ := lt (var 0) (Syn.shift m))
      simp only [List.map_cons, Fm.shift, Fm.subst_eq, subst_gaussSegLen, PTm.subst_zero, Syn.shift] at hopen
      have hi_eq := hopen.impE hi
      ipra_cases (lt_or_le (var 0) (Syn.shift j)) as [hlt_j, hge_j]
          with [hi, hidx_eq, hj_eq_outer, hi_eq]
      · refine .impI ?_
        have hlt_j' : _ ⊢[PRAAx] lt (var 0)
            (gaussMinIdx f (Syn.shift m) (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen)) :=
          gvs_cast_fm (by simp only [j, Syn.shift, subst_gaussMinIdx]) hlt_j
        have hlt := gaussMinIdx_strict_before f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hlt_j'
        exact (valLT_congr (valEq_symm hj_eq_outer) (valEq_symm hi_eq) hlt).wk
      · ipra_cases (lt_or_eq_of_le hge_j) as [hgt', heq']
            with [hi, hidx_eq, hj_eq_outer, hi_eq]
        · refine .impI ?_
          have hgt := lt_congr hidx_eq (.eqRefl (var 0)) hgt'
          have hlt := gaussMaxIdx_strict_after f (Syn.shift x) (Syn.shift sNum) (Syn.shift sDen) hgt hi
          exact (valLT_congr (valEq_symm hj_eq_outer) (valEq_symm hi_eq) hlt).wk
        · refine .impI ?_
          refine gvs_with_hyp0 fun hne => ?_
          exact .botE _ (hne.impE (Prf.eqSymm heq'.wk))
    have hinst : ((gaussSegLen f m x sNum sDen ≐ zero) :: Γ) ⊢[PRAAx]
        lt j m ⟶
        (Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
          valLT (inst2 term (Syn.shift j) (Syn.shift z)) (inst2 term (var 0) (Syn.shift z)))) ⟶
        valEq evalVal (inst2 term j z) := by
      simpa only [Fm.subst_imp, Fm.subst_all, subst_lt, gvs_subst_neg, Fm.subst_eq,
        subst_valLT, subst_valEq, subst_inst2, Syn.subst_var, Syn.inst_zero,
        gvs_up_zero, gvs_up_inst_one, gvs_subst_inst_shift, gvs_subst_up_shift,
        gvs_subst_up_shift', Syn.shift] using Prf.allE j huniq
    have heq_eval := (hinst.impE hj_lt).impE hall_strict
    have hj_term_fin : ((gaussSegLen f m x sNum sDen ≐ zero) :: Γ) ⊢[PRAAx]
        valIsFin (inst2 term j z) := by
      have hinst_j : ((gaussSegLen f m x sNum sDen ≐ zero) :: Γ) ⊢[PRAAx]
          lt j m ⟶ valEq (inst2 term j z) (gaussWeight f j x sNum sDen) := by
        simpa only [Fm.subst_imp, subst_lt, subst_valEq, subst_inst2, subst_gaussWeight,
          Syn.subst_var, Syn.inst_zero, gvs_subst_inst_shift, Syn.shift] using Prf.allE j hterms
      have hw_fin := valIsFin_of_valLE_fin
        (gaussVal_eq_minIdx f x sNum sDen hm).andE₂ hfin
      exact valIsFin_of_valLE_fin (hinst_j.impE hj_lt).andE₁ hw_fin
    have hfin_eval := valIsFin_of_valLE_fin heq_eval.andE₁ hj_term_fin
    exact .botE _ (valIsFin_and_valIsInf_absurd hfin_eval hvanish)
  · exact Order.zero_lt_of_eq_succ hlens

theorem gauss_family_sum_le (G : PTm 2) (K y c : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶ valLE (inst2 G (var 0) (Syn.shift y)) (Syn.shift c))) :
    Γ ⊢[PRAAx] valLE (valSum G K y) (valNatMul K c) := by
  have hle := valSum_mono G (var 1 : PTm 2) K y c (by
    simpa only [inst2, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] using h)
  have hconst := valSum_const (Γ := Γ) (var 1 : PTm 2) K c c (by
    ipra_enter [hi] using [subst_valEq, subst_inst2, gvs_subst_up_shift]
    exact valEq_refl (Syn.shift c))
  exact valLE_trans hle hconst.andE₁

theorem gauss_family_avg_min_witness (G : PTm 2) {K : PTm n} (y δ : PTm n)
    (hK : Γ ⊢[PRAAx] le one K)
    (hle : Γ ⊢[PRAAx] valLE (valSum G K y) (valNatMul K δ)) :
    Γ ⊢[PRAAx] lt (valArgmin G K y) K ⋏ valLE (inst2 G (valArgmin G K y) y) δ :=
  .andI (valArgmin_lt G y hK) (valArgmin_avg_le G y δ hK hle)

theorem gauss_family_avg_max_witness (G : PTm 2) {K : PTm n} (y δ : PTm n)
    (hK : Γ ⊢[PRAAx] le one K)
    (hle : Γ ⊢[PRAAx] valLE (valNatMul K δ) (valSum G K y)) :
    Γ ⊢[PRAAx] lt (valArgmax G K y) K ⋏ valLE δ (inst2 G (valArgmax G K y) y) :=
  .andI (valArgmax_lt G y hK) (valArgmax_avg_ge G y δ hK hle)

theorem gauss_family_sum_le_split_upper (G : PTm 2) {j K : PTm n} (y δ : PTm n)
    (hj : Γ ⊢[PRAAx] lt j K)
    (hbound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      valLE (inst2 G (var 0) (Syn.shift y)) (Syn.shift δ))) :
    Γ ⊢[PRAAx] valLE (valSum G K y) (valAdd (inst2 G j y) (valNatMul (pred K) δ)) := by
  have himp : Γ ⊢[PRAAx] lt j K ⟶
      valLE (valSum G K y) (valAdd (inst2 G j y) (valNatMul (pred K) δ)) := by
    ipra_induct_upto K using [subst_lt, subst_valLE, subst_valSum, subst_valAdd,
      subst_valNatMul, subst_inst2, PTm.subst_pred, gvs_subst_up_shift]
    · exact .impI (lt_zero_absurd _ Prf.hyp0)
    · ipra_step [ih, hk] with [hbound] using [subst_lt, subst_valLE, subst_valSum, subst_valAdd,
        subst_valNatMul, subst_inst2, PTm.subst_pred, gvs_subst_up_shift, gvs_subst_up_shift']
      ipra_scope k sh Δ shifting [j, y, δ, K]
      refine .impI ?_
      refine gvs_with_hyp0 fun hj_lt_succ => ?_
      have ih_w : (lt j' (succ k) :: Δ) ⊢[PRAAx] lt j' k ⟶
          valLE (valSum G k y') (valAdd (inst2 G j' y') (valNatMul (pred k) δ')) := ih.wk
      have hk_w : (lt j' (succ k) :: Δ) ⊢[PRAAx] lt k K' := hk.wk
      have hbound_w : (lt j' (succ k) :: Δ) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K') ⟶
          valLE (inst2 G (var 0) (Syn.shift y')) (Syn.shift δ')) := hbound.wk
      have hsub_bd : (lt j' (succ k) :: Δ) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
          valLE (inst2 G (var 0) (Syn.shift y')) (Syn.shift δ')) := by
        ipra_enter [hi] with [hk_w] using [subst_valLE, subst_inst2, gvs_subst_up_shift,
          gvs_subst_up_shift']
        have hopen := hbound_w.allOpen.wk (ψ := lt (var 0) (Syn.shift k))
        simp only [List.map_cons, Fm.shift, subst_lt, PTm.subst_succ] at hopen
        exact hopen.impE (gvs_lt_trans hi hk_w)
      have hk_bd : (lt j' (succ k) :: Δ) ⊢[PRAAx] valLE (inst2 G k y') δ' := by
        have hinst : (lt j' (succ k) :: Δ) ⊢[PRAAx] lt k K' ⟶ valLE (inst2 G k y') δ' := by
          dsimp only [K', y', δ', sh, Syn.shift] at hbound_w ⊢
          simpa only [Fm.subst_imp, subst_lt, subst_valLE, subst_inst2,
            Syn.subst_var, Syn.inst_zero, gvs_subst_inst_shift, Syn.shift] using Prf.allE k hbound_w
        exact hinst.impE hk_w
      have hpred : (lt j' (succ k) :: Δ) ⊢[PRAAx] pred (succ k) ≐ k := pred_succ k
      ipra_cases (Order.lt_succ_cases hj_lt_succ) as [hj_lt, hj_eq] with [ih_w, hsub_bd, hk_bd, hpred]
      · have ih_k := ih_w.impE hj_lt
        have hk_pos := lt_of_le_of_lt (zero_le j') hj_lt
        have hk_succ := Common.pos_of_one_le hk_pos
        have hsum_step := valAdd_mono ih_k hk_bd
        have hnat_mul := valEq_trans (valEq_symm (valNatMul_succ (pred k) δ'))
          (valEq_of_eq (congrValNatMul hk_succ.eqSymm (.eqRefl δ')))
        have hpred_eq := congrValNatMul hpred.eqSymm (.eqRefl δ')
        have hr := valEq_trans (valAdd_assoc (inst2 G j' y') (valNatMul (pred k) δ') δ')
          (valAdd_congr (valEq_refl _) (valEq_trans hnat_mul (valEq_of_eq hpred_eq)))
        exact valLE_congr (valEq_symm (valEq_of_eq (valSum_succ G k y'))) hr hsum_step
      · have hsum_k := gauss_family_sum_le G k y' δ' hsub_bd
        have hstep := valAdd_mono hsum_k (gvs_valLE_of_eq (congrInst2 G hj_eq.eqSymm (.eqRefl y')))
        have hnat_pred := congrValNatMul hpred.eqSymm (.eqRefl δ')
        have hr := valEq_trans (valAdd_comm (valNatMul k δ') (inst2 G j' y'))
          (valAdd_congr (valEq_refl _) (valEq_of_eq hnat_pred))
        exact valLE_congr (valEq_symm (valEq_of_eq (valSum_succ G k y'))) hr hstep
  exact himp.impE hj

theorem gauss_family_pointwise_slack (G : PTm 2) {j K : PTm n} (y u δ : PTm n)
    (hj : Γ ⊢[PRAAx] lt j K)
    (havg : Γ ⊢[PRAAx] valLE (valNatMul K u) (valSum G K y))
    (hbound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      valLE (inst2 G (var 0) (Syn.shift y)) (Syn.shift δ))) :
    Γ ⊢[PRAAx] valLE (valNatMul K u) (valAdd (inst2 G j y) (valNatMul (pred K) δ)) :=
  valLE_trans havg (gauss_family_sum_le_split_upper G y δ hj hbound)

/-! ## Section 5: Instantiation to Extended `p`-adic Valuations on `ℕ` and `ℤ` -/

/-- Extended `p`-adic valuation `v_p(m) ∈ ℚ≥0 ∪ {∞}` for `m : ℕ`, with `v_p(0) = ∞`. -/
def padicExtVal (p m : PTm n) : PTm n :=
  valIte m valInf (valFin (val p m) one)

@[simp] theorem subst_padicExtVal {k : ℕ} (σ : Fin n → PTm k) (p m : PTm n) :
    Syn.subst σ (padicExtVal p m) = padicExtVal (Syn.subst σ p) (Syn.subst σ m) := by
  simp only [padicExtVal, subst_valIte, subst_valInf, subst_valFin, subst_val, PTm.subst_succ,
    PTm.subst_zero]

theorem padicExtVal_zero (p : PTm n) : Γ ⊢[PRAAx] padicExtVal p zero ≐ valInf :=
  valIte_zero _ _ (.eqRefl zero)

theorem padicExtVal_pos (p : PTm n) {m : PTm n} (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] padicExtVal p m ≐ valFin (val p m) one :=
  valIte_pos _ _ hm

theorem padicExtVal_congr (p : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] padicExtVal p a ≐ padicExtVal p b := by
  ipra_congr (padicExtVal (var 0) (var 1) : PTm 2) with [.eqRefl p, h]

theorem padicExtVal_isInf {p m : PTm n} (hm : Γ ⊢[PRAAx] m ≐ zero) :
    Γ ⊢[PRAAx] valIsInf (padicExtVal p m) :=
  gvs_valIsInf_of_eq_inf (valIte_zero (valInf : PTm n) (valFin (val p m) one) hm)

theorem padicExtVal_isFin {p m : PTm n} (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] valIsFin (padicExtVal p m) :=
  .impE (valIsFin_congr (padicExtVal_pos p hm).eqSymm) (valFin_isFin _ _)

theorem padicExtVal_isFin_elim {p m : PTm n} (hfin : Γ ⊢[PRAAx] valIsFin (padicExtVal p m)) :
    Γ ⊢[PRAAx] le one m := by
  ipra_cases (zero_or_succ m) as [hm0, hms] with [hfin]
  · exact .botE _ (valIsFin_and_valIsInf_absurd hfin (padicExtVal_isInf hm0))
  · exact Order.zero_lt_of_eq_succ hms

theorem padicExtVal_one {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] valEq (padicExtVal p one) valZero := by
  have he := (padicExtVal_pos p (le_refl one)).eqTrans
    (congrPairT (.eqRefl zero) (congrPairT (val_one hp) (.eqRefl (pred one))))
  exact valEq_of_eq he

theorem padicExtVal_mul {p : PTm n} (a b : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] valEq (padicExtVal p (a * b)) (valAdd (padicExtVal p a) (padicExtVal p b)) := by
  ipra_cases (zero_or_succ a) as [ha0, has] with [hp]
  · have hab0 : _ ⊢[PRAAx] a * b ≐ zero := (congrMul ha0 (.eqRefl b)).eqTrans (zero_mul b)
    exact valEq_trans (valEq_inf_of_isInf (padicExtVal_isInf hab0))
      (valEq_symm (valEq_inf_of_isInf (valAdd_inf_left _ (padicExtVal_isInf ha0))))
  · ipra_cases (zero_or_succ b) as [hb0, hbs] with [hp, has]
    · have hab0 : _ ⊢[PRAAx] a * b ≐ zero := (congrMul (.eqRefl a) hb0).eqTrans (mul_zero a)
      exact valEq_trans (valEq_inf_of_isInf (padicExtVal_isInf hab0))
        (valEq_symm (valEq_inf_of_isInf (valAdd_inf_right _ (padicExtVal_isInf hb0))))
    · have ha1 := Order.zero_lt_of_eq_succ has
      have hb1 := Order.zero_lt_of_eq_succ hbs
      have hab1 := gvs_one_le_mul ha1 hb1
      have hmul_val := val_mul hp has hbs
      have hl : _ ⊢[PRAAx] padicExtVal p (a * b) ≐ valFin (val p a + val p b) one :=
        (padicExtVal_pos p hab1).eqTrans (congrPairT (.eqRefl zero) (congrPairT hmul_val (.eqRefl (pred one))))
      have hpa := valEq_of_eq (padicExtVal_pos p ha1)
      have hpb := valEq_of_eq (padicExtVal_pos p hb1)
      have hadd := valEq_trans (valAdd_congr hpa hpb)
        (valAdd_valFin (val p a) one (val p b) one (le_refl one) (le_refl one))
      have hr := valEq_trans hadd (valEq_valFin (val p a * one + val p b * one) (one * one)
        (val p a + val p b) one (gvs_one_le_mul (le_refl one) (le_refl one)) (le_refl one) (by ipra_ring))
      exact valEq_trans (valEq_of_eq hl) (valEq_symm hr)

theorem padicExtVal_pw {p : PTm n} (a k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] valEq (padicExtVal p (pw a k)) (valNatMul k (padicExtVal p a)) := by
  ipra_induct k using [subst_valEq, subst_padicExtVal, subst_valNatMul, gvs_subst_pw]
  · have h0 := valEq_of_eq (padicExtVal_congr p (pw_zero (Γ := Γ) a))
    exact valEq_trans h0 (valEq_trans (padicExtVal_one (gvs_prime_ge_two hp))
      (valEq_symm (valEq_of_eq (valNatMul_zero (padicExtVal p a)))))
  · ipra_step [ih] with [hp] using [subst_valEq, subst_padicExtVal, subst_valNatMul,
      gvs_subst_pw, gvs_subst_prime, gvs_subst_up_shift]
    ipra_scope t sh Δ shifting [p, a]
    have hpw := valEq_of_eq (padicExtVal_congr p' (pw_succ (Γ := Δ) a' t))
    have hmul := valEq_trans hpw (padicExtVal_mul (pw a' t) a' hp)
    have hstep := valEq_trans hmul (valAdd_congr ih (valEq_refl (padicExtVal p' a')))
    exact valEq_trans hstep (valEq_symm (valNatMul_succ t (padicExtVal p' a')))

theorem padicExtVal_add_ge {p : PTm n} (a b : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] valLE (valMin (padicExtVal p a) (padicExtVal p b)) (padicExtVal p (a + b)) := by
  ipra_cases (zero_or_succ (a + b)) as [hs0, hss] with [hp]
  · exact valLE_inf_right _ (padicExtVal_isInf hs0)
  · ipra_cases (zero_or_succ a) as [ha0, has] with [hp, hss]
    · have hab : _ ⊢[PRAAx] a + b ≐ b := (congrAdd ha0 (.eqRefl b)).eqTrans (zero_add b)
      have hmin := valEq_symm (valMin_valEq_right (valLE_inf_right (padicExtVal p b) (padicExtVal_isInf (p := p) ha0)))
      exact valLE_congr hmin (valEq_of_eq (padicExtVal_congr p hab).eqSymm) (valLE_refl (padicExtVal p b))
    · ipra_cases (zero_or_succ b) as [hb0, hbs] with [hp, hss, has]
      · have hab : _ ⊢[PRAAx] a + b ≐ a := (congrAdd (.eqRefl a) hb0).eqTrans (add_zero a)
        have hmin := valEq_of_eq (valMin_inf_right (padicExtVal p a) (padicExtVal_isInf (p := p) hb0))
        exact valLE_congr (valEq_symm hmin) (valEq_of_eq (padicExtVal_congr p hab).eqSymm) (valLE_refl (padicExtVal p a))
      · have ha1 := Order.zero_lt_of_eq_succ has
        have hb1 := Order.zero_lt_of_eq_succ hbs
        have hs1 := Order.zero_lt_of_eq_succ hss
        have hpa := padicExtVal_pos p ha1
        have hpb := padicExtVal_pos p hb1
        have hps := padicExtVal_pos p hs1
        ipra_cases (valLE_or_valLT (padicExtVal p a) (padicExtVal p b)) as [hle_ab, hlt_ba]
            with [hp, hss, hpa, hpb, hps]
        · have hnat_le := valLE_valFin_elim (le_refl one) (le_refl one)
            (valLE_congr (valEq_of_eq hpa) (valEq_of_eq hpb) hle_ab)
          have hle_va_vb : _ ⊢[PRAAx] le (val p a) (val p b) :=
            le_congr (Common.mul_one_right _) (Common.mul_one_right _) hnat_le
          have hle_sum := val_add_ge hp hss (le_refl (val p a)) hle_va_vb
          have hmin := valMin_eq_left hle_ab
          have hval_le := valLE_valFin (val p a) one (val p (a + b)) one (le_refl one) (le_refl one)
            (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm hle_sum)
          exact valLE_congr (valEq_symm (valEq_of_eq (hmin.eqTrans hpa))) (valEq_symm (valEq_of_eq hps)) hval_le
        · have hnat_lt := valLT_valFin_elim (le_refl one) (le_refl one)
            (valLT_congr (valEq_of_eq hpb) (valEq_of_eq hpa) hlt_ba)
          have hlt_vb_va : _ ⊢[PRAAx] lt (val p b) (val p a) :=
            lt_congr (Common.mul_one_right _) (Common.mul_one_right _) hnat_lt
          have hle_sum := val_add_ge hp hss (le_of_lt hlt_vb_va) (le_refl (val p b))
          have hmin := valMin_eq_right hlt_ba
          have hval_le := valLE_valFin (val p b) one (val p (a + b)) one (le_refl one) (le_refl one)
            (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm hle_sum)
          exact valLE_congr (valEq_symm (valEq_of_eq (hmin.eqTrans hpb))) (valEq_symm (valEq_of_eq hps)) hval_le

theorem padicExtVal_add_eq {p : PTm n} (a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hlt : Γ ⊢[PRAAx] valLT (padicExtVal p a) (padicExtVal p b)) :
    Γ ⊢[PRAAx] valEq (padicExtVal p (a + b)) (padicExtVal p a) := by
  have ha1 := padicExtVal_isFin_elim (valIsFin_of_valLT hlt)
  have has := Common.pos_of_one_le ha1
  have hs1 := gvs_add_eq_succ_pred_left ha1 b
  ipra_cases (zero_or_succ b) as [hb0, hbs] with [hp, hlt, ha1, has, hs1]
  · have hab : _ ⊢[PRAAx] a + b ≐ a := (congrAdd (.eqRefl a) hb0).eqTrans (add_zero a)
    exact valEq_of_eq (padicExtVal_congr p hab)
  · have hb1 := Order.zero_lt_of_eq_succ hbs
    have hnat_lt := valLT_valFin_elim (le_refl one) (le_refl one)
      (valLT_congr (valEq_of_eq (padicExtVal_pos p ha1)) (valEq_of_eq (padicExtVal_pos p hb1)) hlt)
    have hlt_va_vb : _ ⊢[PRAAx] lt (val p a) (val p b) :=
      lt_congr (Common.mul_one_right _) (Common.mul_one_right _) hnat_lt
    have heq_v := val_add_eq hp has hlt_va_vb
    have hres := (padicExtVal_pos p hs1).eqTrans
      (congrPairT (.eqRefl zero) (congrPairT heq_v (.eqRefl (pred one))))
    exact valEq_of_eq (hres.eqTrans (padicExtVal_pos p ha1).eqSymm)

/-- Encode a `ZT n` integer term as a single paired `PTm n` term. -/
def zEncode (u : ZT n) : PTm n := pairT u.pos u.neg

/-- Decode a paired `PTm n` term back to a `ZT n` integer term. -/
def zDecode (c : PTm n) : ZT n := ⟨fstT c, sndT c⟩

/-- Coded integer `0`. -/
def zCodeZero : PTm n := pairT zero zero

/-- Coded integer `1`. -/
def zCodeOne : PTm n := pairT one zero

/-- Coded natural number `a`. -/
def zCodeOfNat (a : PTm n) : PTm n := pairT a zero

/-- Coded integer addition `c + d`. -/
def zCodeAdd (c d : PTm n) : PTm n := pairT (fstT c + fstT d) (sndT c + sndT d)

/-- Coded integer negation `-c`. -/
def zCodeNeg (c : PTm n) : PTm n := pairT (sndT c) (fstT c)

/-- Coded integer subtraction `c - d`. -/
def zCodeSub (c d : PTm n) : PTm n := zCodeAdd c (zCodeNeg d)

/-- Coded integer multiplication `c * d`. -/
def zCodeMul (c d : PTm n) : PTm n :=
  pairT (fstT c * fstT d + sndT c * sndT d) (fstT c * sndT d + sndT c * fstT d)

/-- Coded integer power `c^k`. -/
def zCodePow (c k : PTm n) : PTm n :=
  ap2 (rec2 zCodeOne (zCodeMul (var 1) (var 2))) k c

/-- Absolute value `|c|` of a coded integer `c`. -/
def zCodeAbs (c : PTm n) : PTm n := zabs (zDecode c)

/-- Coded integer equality formula. -/
def zCodeEq (c d : PTm n) : Fm PTm n := ZT.eq (zDecode c) (zDecode d)

@[simp] theorem subst_zCodeZero {k : ℕ} (σ : Fin n → PTm k) :
    Syn.subst σ (zCodeZero : PTm n) = zCodeZero := by
  simp [zCodeZero, subst_pairT]

@[simp] theorem subst_zCodeOne {k : ℕ} (σ : Fin n → PTm k) :
    Syn.subst σ (zCodeOne : PTm n) = zCodeOne := by
  simp [zCodeOne, subst_pairT]

@[simp] theorem subst_zCodeOfNat {k : ℕ} (σ : Fin n → PTm k) (a : PTm n) :
    Syn.subst σ (zCodeOfNat a) = zCodeOfNat (Syn.subst σ a) := by
  simp [zCodeOfNat, subst_pairT]

@[simp] theorem subst_zCodeAdd {k : ℕ} (σ : Fin n → PTm k) (c d : PTm n) :
    Syn.subst σ (zCodeAdd c d) = zCodeAdd (Syn.subst σ c) (Syn.subst σ d) := by
  simp [zCodeAdd, subst_pairT, subst_fstT, subst_sndT]

@[simp] theorem subst_zCodeNeg {k : ℕ} (σ : Fin n → PTm k) (c : PTm n) :
    Syn.subst σ (zCodeNeg c) = zCodeNeg (Syn.subst σ c) := by
  simp [zCodeNeg, subst_pairT, subst_fstT, subst_sndT]

@[simp] theorem subst_zCodeSub {k : ℕ} (σ : Fin n → PTm k) (c d : PTm n) :
    Syn.subst σ (zCodeSub c d) = zCodeSub (Syn.subst σ c) (Syn.subst σ d) := by
  simp [zCodeSub]

@[simp] theorem subst_zCodeMul {k : ℕ} (σ : Fin n → PTm k) (c d : PTm n) :
    Syn.subst σ (zCodeMul c d) = zCodeMul (Syn.subst σ c) (Syn.subst σ d) := by
  simp [zCodeMul, subst_pairT, subst_fstT, subst_sndT]

@[simp] theorem subst_zCodePow {k : ℕ} (σ : Fin n → PTm k) (c m : PTm n) :
    Syn.subst σ (zCodePow c m) = zCodePow (Syn.subst σ c) (Syn.subst σ m) := by
  simp [zCodePow, subst_ap2]

@[simp] theorem subst_zCodeAbs {k : ℕ} (σ : Fin n → PTm k) (c : PTm n) :
    Syn.subst σ (zCodeAbs c) = zCodeAbs (Syn.subst σ c) := by
  simp [zCodeAbs, zabs, ad, zDecode, subst_fstT, subst_sndT]

@[simp] theorem subst_zCodeEq {k : ℕ} (σ : Fin n → PTm k) (c d : PTm n) :
    (zCodeEq c d).subst σ = zCodeEq (Syn.subst σ c) (Syn.subst σ d) := by
  simp [zCodeEq, zDecode, ZT.eq, subst_fstT, subst_sndT]

theorem zCodePow_zero (c : PTm n) : Γ ⊢[PRAAx] zCodePow c zero ≐ zCodeOne := by
  simpa [zCodePow, subst_zCodeOne] using rec2_zero (Γ := Γ) zCodeOne (zCodeMul (var 1) (var 2)) c

theorem zCodePow_succ (c k : PTm n) : Γ ⊢[PRAAx] zCodePow c (succ k) ≐ zCodeMul (zCodePow c k) c := by
  have h := rec2_succ (Γ := Γ) zCodeOne (zCodeMul (var 1) (var 2)) k c
  simp only [subst_zCodeMul, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h

private theorem zDecode_pairT_toZ (a b : PTm n) :
    ZT.toZ Γ (zDecode (pairT a b)) = ZT.toZ Γ ⟨a, b⟩ :=
  ZT.toZ_eq (congrAdd (fst_pair a b) (snd_pair a b).eqSymm)

theorem zCodeAbs_congr {c d : PTm n} (h : Γ ⊢[PRAAx] zCodeEq c d) :
    Γ ⊢[PRAAx] zCodeAbs c ≐ zCodeAbs d :=
  zabs_congr (ZT.toZ_eq h)

theorem zCodeAbs_zero_iff (c : PTm n) :
    Γ ⊢[PRAAx] (zCodeEq c zCodeZero ⟶ zCodeAbs c ≐ zero) ⋏
      (zCodeAbs c ≐ zero ⟶ zCodeEq c zCodeZero) := by
  refine .andI (.impI ?_) (.impI ?_)
  · refine gvs_with_hyp0 fun h0 => ?_
    have heq : ((zCodeEq c zCodeZero) :: Γ) ⊢[PRAAx] ZT.eq (zDecode zCodeZero) (ZT.ofNat zero) :=
      ZT.derive (by rw [zCodeZero, zDecode_pairT_toZ]; rfl)
    exact (zCodeAbs_congr h0).eqTrans ((zabs_congr (ZT.toZ_eq heq)).eqTrans (zabs_ofNat zero))
  · have hz : ((zCodeAbs c ≐ zero) :: Γ) ⊢[PRAAx] zCodeAbs c ≐ zero := Prf.hyp0
    have h1 := Common.add_eq_zero_left hz
    have h2 := Common.add_eq_zero_right hz
    have heq := le_antisymm h1 h2
    exact ZT.derive (by
      have hf : ((zCodeAbs c ≐ zero) :: Γ) ⊢[PRAAx] ZT.eq (zDecode c) ⟨sndT c, sndT c⟩ :=
        congrAdd heq (.eqRefl (sndT c))
      rw [ZT.toZ_eq hf, zCodeZero, zDecode_pairT_toZ]
      simp [ZT.toZ])

theorem zCodeAbs_neg (c : PTm n) : Γ ⊢[PRAAx] zCodeAbs (zCodeNeg c) ≐ zCodeAbs c := by
  have heq : ZT.toZ Γ (zDecode (zCodeNeg c)) = ZT.toZ Γ (-zDecode c) := by
    rw [zCodeNeg, zDecode_pairT_toZ]; rfl
  exact (zabs_congr heq).eqTrans (zabs_neg (zDecode c))

theorem zCodeAbs_ofNat (a : PTm n) : Γ ⊢[PRAAx] zCodeAbs (zCodeOfNat a) ≐ a := by
  have heq : ZT.toZ Γ (zDecode (zCodeOfNat a)) = ZT.toZ Γ (ZT.ofNat a) := by
    rw [zCodeOfNat, zDecode_pairT_toZ]; rfl
  exact (zabs_congr heq).eqTrans (zabs_ofNat a)

theorem zCodeAbs_mul (c d : PTm n) : Γ ⊢[PRAAx] zCodeAbs (zCodeMul c d) ≐ zCodeAbs c * zCodeAbs d := by
  have heq : ZT.toZ Γ (zDecode (zCodeMul c d)) = ZT.toZ Γ (zDecode c * zDecode d) := by
    rw [zCodeMul, zDecode_pairT_toZ]; rfl
  exact (zabs_congr heq).eqTrans (LeanProofs.IPRA.Foundations.GapDecision.zabs_mul (zDecode c) (zDecode d))

theorem zCodeAbs_pow (c k : PTm n) : Γ ⊢[PRAAx] zCodeAbs (zCodePow c k) ≐ pw (zCodeAbs c) k := by
  ipra_induct k using [subst_zCodeAbs, subst_zCodePow, gvs_subst_pw]
  · have hpow0 : Γ ⊢[PRAAx] ZT.eq (zDecode (zCodePow c zero)) (zDecode zCodeOne) :=
      congrAdd (congrFst (zCodePow_zero c)) (congrSnd (zCodePow_zero c)).eqSymm
    exact ((zCodeAbs_congr hpow0).eqTrans (zCodeAbs_ofNat one)).eqTrans (pw_zero (zCodeAbs c)).eqSymm
  · ipra_step [ih] using [subst_zCodeAbs, subst_zCodePow, gvs_subst_pw]
    ipra_scope t sh Δ shifting [c]
    have hpow_s : Δ ⊢[PRAAx] ZT.eq (zDecode (zCodePow c' (succ t)))
        (zDecode (zCodeMul (zCodePow c' t) c')) :=
      congrAdd (congrFst (zCodePow_succ c' t)) (congrSnd (zCodePow_succ c' t)).eqSymm
    have h1 := (zCodeAbs_congr hpow_s).eqTrans (zCodeAbs_mul (zCodePow c' t) c')
    exact (h1.eqTrans (congrMul ih (.eqRefl (zCodeAbs c')))).eqTrans (pw_succ (zCodeAbs c') t).eqSymm

private theorem zCodeAbs_eq_of_le (c : PTm n) (h : Γ ⊢[PRAAx] le (sndT c) (fstT c)) :
    Γ ⊢[PRAAx] zCodeAbs c ≐ monus (fstT c) (sndT c) := by
  unfold zCodeAbs zabs ad zDecode
  exact (congrAdd (.eqRefl _) h).eqTrans (add_zero _)

private theorem zCodeAbs_eq_of_le_neg (c : PTm n) (h : Γ ⊢[PRAAx] le (fstT c) (sndT c)) :
    Γ ⊢[PRAAx] zCodeAbs c ≐ monus (sndT c) (fstT c) := by
  unfold zCodeAbs zabs ad zDecode
  exact (congrAdd h (.eqRefl _)).eqTrans (zero_add _)

private theorem zCodeAbs_sub_ge_case (c d : PTm n)
    (hcf : Γ ⊢[PRAAx] fstT c ≐ sndT c + monus (fstT c) (sndT c))
    (hdf : Γ ⊢[PRAAx] sndT d ≐ fstT d + monus (sndT d) (fstT d))
    (hdc : Γ ⊢[PRAAx] le (zCodeAbs d) (zCodeAbs c))
    (hc_eq : Γ ⊢[PRAAx] zCodeAbs c ≐ monus (fstT c) (sndT c))
    (hd_eq : Γ ⊢[PRAAx] zCodeAbs d ≐ monus (sndT d) (fstT d)) :
    Γ ⊢[PRAAx] zCodeAbs (zCodeAdd c d) + zCodeAbs d ≐ zCodeAbs c := by
  have add_left_cancel_nat {w x y : PTm n}
      (h : Γ ⊢[PRAAx] w + x ≐ w + y) : Γ ⊢[PRAAx] x ≐ y := by
    have h1 := (add_monus x w).eqSymm.eqTrans (congrMonus ((add_comm w x).eqSymm.eqTrans h) (.eqRefl w))
    exact h1.eqTrans ((congrMonus (add_comm w y) (.eqRefl w)).eqTrans (add_monus y w))
  have hdc_eq := eq_add_of_le (le_congr hd_eq hc_eq hdc)
  have hcd_le : Γ ⊢[PRAAx] le (sndT c + sndT d) (fstT c + fstT d) := by
    have hs1 := congrAdd hcf (.eqRefl (fstT d))
    have hs2 := hs1.eqTrans (congrAdd (congrAdd (.eqRefl (sndT c)) hdc_eq) (.eqRefl (fstT d)))
    have htmp : Γ ⊢[PRAAx] sndT c + (monus (sndT d) (fstT d) + monus (monus (fstT c) (sndT c)) (monus (sndT d) (fstT d))) + fstT d ≐
        (sndT c + (fstT d + monus (sndT d) (fstT d))) + monus (monus (fstT c) (sndT c)) (monus (sndT d) (fstT d)) := by ipra_ring
    have hs3 := (hs2.eqTrans htmp).eqTrans (congrAdd (congrAdd (.eqRefl (sndT c)) hdf.eqSymm) (.eqRefl _))
    exact le_of_eq_add hs3
  have hfp : Γ ⊢[PRAAx] fstT (zCodeAdd c d) ≐ fstT c + fstT d := fst_pair _ _
  have hsp : Γ ⊢[PRAAx] sndT (zCodeAdd c d) ≐ sndT c + sndT d := snd_pair _ _
  have hcd_abs : Γ ⊢[PRAAx] zCodeAbs (zCodeAdd c d) ≐
      monus (monus (fstT c) (sndT c)) (monus (sndT d) (fstT d)) := by
    have hm := (zCodeAbs_eq_of_le (zCodeAdd c d) (le_congr hsp.eqSymm hfp.eqSymm hcd_le)).eqTrans
      (congrMonus hfp hsp)
    have hr1 := congrAdd hcf (.eqRefl (fstT d))
    have hr2 := hr1.eqTrans (congrAdd (congrAdd (.eqRefl _) hdc_eq) (.eqRefl _))
    have hr3 : Γ ⊢[PRAAx] sndT c + (monus (sndT d) (fstT d) + monus (monus (fstT c) (sndT c)) (monus (sndT d) (fstT d))) + fstT d ≐
        sndT c + (fstT d + monus (sndT d) (fstT d)) + monus (monus (fstT c) (sndT c)) (monus (sndT d) (fstT d)) := by ipra_ring
    have hr4 := (hr2.eqTrans hr3).eqTrans (congrAdd (congrAdd (.eqRefl _) hdf.eqSymm) (.eqRefl _))
    exact hm.eqTrans (add_left_cancel_nat ((eq_add_of_le hcd_le).eqSymm.eqTrans hr4))
  exact (congrAdd hcd_abs hd_eq).eqTrans ((add_comm _ _).eqTrans (hdc_eq.eqSymm.eqTrans hc_eq.eqSymm))

private theorem zCodeAbs_sub_lt_case (c d : PTm n)
    (hcf : Γ ⊢[PRAAx] fstT c ≐ sndT c + monus (fstT c) (sndT c))
    (hdf : Γ ⊢[PRAAx] sndT d ≐ fstT d + monus (sndT d) (fstT d))
    (hcd : Γ ⊢[PRAAx] lt (zCodeAbs c) (zCodeAbs d))
    (hc_eq : Γ ⊢[PRAAx] zCodeAbs c ≐ monus (fstT c) (sndT c))
    (hd_eq : Γ ⊢[PRAAx] zCodeAbs d ≐ monus (sndT d) (fstT d)) :
    Γ ⊢[PRAAx] zCodeAbs (zCodeAdd c d) + zCodeAbs c ≐ zCodeAbs d := by
  have add_left_cancel_nat {w x y : PTm n}
      (h : Γ ⊢[PRAAx] w + x ≐ w + y) : Γ ⊢[PRAAx] x ≐ y := by
    have h1 := (add_monus x w).eqSymm.eqTrans (congrMonus ((add_comm w x).eqSymm.eqTrans h) (.eqRefl w))
    exact h1.eqTrans ((congrMonus (add_comm w y) (.eqRefl w)).eqTrans (add_monus y w))
  have hcd_eq := eq_add_of_le (le_of_lt (lt_congr hc_eq hd_eq hcd))
  have hcd_le : Γ ⊢[PRAAx] le (fstT c + fstT d) (sndT c + sndT d) := by
    have hs1 := congrAdd (.eqRefl (sndT c)) hdf
    have hs2 := hs1.eqTrans (congrAdd (.eqRefl (sndT c)) (congrAdd (.eqRefl (fstT d)) hcd_eq))
    have hs3 : Γ ⊢[PRAAx] sndT c + (fstT d + (monus (fstT c) (sndT c) + monus (monus (sndT d) (fstT d)) (monus (fstT c) (sndT c)))) ≐
        ((sndT c + monus (fstT c) (sndT c)) + fstT d) + monus (monus (sndT d) (fstT d)) (monus (fstT c) (sndT c)) := by ipra_ring
    exact le_of_eq_add ((hs2.eqTrans hs3).eqTrans (congrAdd (congrAdd hcf.eqSymm (.eqRefl (fstT d))) (.eqRefl _)))
  have hfp : Γ ⊢[PRAAx] fstT (zCodeAdd c d) ≐ fstT c + fstT d := fst_pair _ _
  have hsp : Γ ⊢[PRAAx] sndT (zCodeAdd c d) ≐ sndT c + sndT d := snd_pair _ _
  have hcd_abs : Γ ⊢[PRAAx] zCodeAbs (zCodeAdd c d) ≐
      monus (monus (sndT d) (fstT d)) (monus (fstT c) (sndT c)) := by
    have hm := (zCodeAbs_eq_of_le_neg (zCodeAdd c d) (le_congr hfp.eqSymm hsp.eqSymm hcd_le)).eqTrans
      (congrMonus hsp hfp)
    have hr1 := congrAdd (.eqRefl (sndT c)) hdf
    have hr2 := hr1.eqTrans (congrAdd (.eqRefl (sndT c)) (congrAdd (.eqRefl (fstT d)) hcd_eq))
    have hr3 : Γ ⊢[PRAAx] sndT c + (fstT d + (monus (fstT c) (sndT c) + monus (monus (sndT d) (fstT d)) (monus (fstT c) (sndT c)))) ≐
        ((sndT c + monus (fstT c) (sndT c)) + fstT d) + monus (monus (sndT d) (fstT d)) (monus (fstT c) (sndT c)) := by ipra_ring
    have hr4 := (hr2.eqTrans hr3).eqTrans (congrAdd (congrAdd hcf.eqSymm (.eqRefl (fstT d))) (.eqRefl _))
    exact hm.eqTrans (add_left_cancel_nat ((eq_add_of_le hcd_le).eqSymm.eqTrans hr4))
  exact (congrAdd hcd_abs hc_eq).eqTrans ((add_comm _ _).eqTrans (hcd_eq.eqSymm.eqTrans hd_eq.eqSymm))

private theorem zCodeAbs_add_nonneg_cases (c d : PTm n) (hcp : Γ ⊢[PRAAx] le (sndT c) (fstT c)) :
    Γ ⊢[PRAAx] (zCodeAbs (zCodeAdd c d) ≐ zCodeAbs c + zCodeAbs d) ⋎
      ((zCodeAbs (zCodeAdd c d) + zCodeAbs d ≐ zCodeAbs c) ⋎
       (zCodeAbs (zCodeAdd c d) + zCodeAbs c ≐ zCodeAbs d)) := by
  have add_left_cancel_nat {w x y : PTm n}
      (h : (le (sndT d) (fstT d) :: Γ) ⊢[PRAAx] w + x ≐ w + y) : (le (sndT d) (fstT d) :: Γ) ⊢[PRAAx] x ≐ y := by
    have h1 := (add_monus x w).eqSymm.eqTrans (congrMonus ((add_comm w x).eqSymm.eqTrans h) (.eqRefl w))
    exact h1.eqTrans ((congrMonus (add_comm w y) (.eqRefl w)).eqTrans (add_monus y w))
  have hc_eq := zCodeAbs_eq_of_le c hcp
  have hcf := eq_add_of_le hcp
  ipra_cases (gvs_le_or_le (sndT d) (fstT d)) as [hdp, hdn] with [hcp, hc_eq, hcf]
  · have hd_ab := eq_add_of_le hdp
    have hcd_le := Common.add_le_add hcp hdp
    have hcd_ab := eq_add_of_le hcd_le
    have hd_eq := zCodeAbs_eq_of_le d hdp
    have hfp := fst_pair (Γ := le (sndT d) (fstT d) :: Γ) (fstT c + fstT d) (sndT c + sndT d)
    have hsp := snd_pair (Γ := le (sndT d) (fstT d) :: Γ) (fstT c + fstT d) (sndT c + sndT d)
    have hcd_eq := (zCodeAbs_eq_of_le (zCodeAdd c d) (le_congr hsp.eqSymm hfp.eqSymm hcd_le)).eqTrans
      (congrMonus hfp hsp)
    have h1 : (le (sndT d) (fstT d) :: Γ) ⊢[PRAAx] (sndT c + sndT d) + monus (fstT c + fstT d) (sndT c + sndT d) ≐
        (sndT c + sndT d) + (monus (fstT c) (sndT c) + monus (fstT d) (sndT d)) :=
      hcd_ab.eqSymm.eqTrans ((congrAdd hcf hd_ab).eqTrans (by ipra_ring))
    have hnat := add_left_cancel_nat h1
    exact .orI₁ ((hcd_eq.eqTrans hnat).eqTrans (congrAdd hc_eq.eqSymm hd_eq.eqSymm))
  · have hdf := eq_add_of_le hdn
    have hd_eq := zCodeAbs_eq_of_le_neg d hdn
    ipra_cases (gvs_le_or_lt (zCodeAbs d) (zCodeAbs c)) as [hdc, hcd]
        with [hcp, hdn, hcf, hdf, hc_eq, hd_eq]
    · exact .orI₂ (.orI₁ (zCodeAbs_sub_ge_case c d hcf hdf hdc hc_eq hd_eq))
    · exact .orI₂ (.orI₂ (zCodeAbs_sub_lt_case c d hcf hdf hcd hc_eq hd_eq))

theorem zCodeAbs_add_cases (c d : PTm n) :
    Γ ⊢[PRAAx] (zCodeAbs (zCodeAdd c d) ≐ zCodeAbs c + zCodeAbs d) ⋎
      ((zCodeAbs (zCodeAdd c d) + zCodeAbs d ≐ zCodeAbs c) ⋎
       (zCodeAbs (zCodeAdd c d) + zCodeAbs c ≐ zCodeAbs d)) := by
  ipra_cases (gvs_le_or_le (sndT c) (fstT c)) as [hcp, hcn]
  · exact zCodeAbs_add_nonneg_cases c d hcp
  · have hcn' : _ ⊢[PRAAx] le (sndT (zCodeNeg c)) (fstT (zCodeNeg c)) :=
      le_congr (snd_pair _ _).eqSymm (fst_pair _ _).eqSymm hcn
    have hcases := zCodeAbs_add_nonneg_cases (zCodeNeg c) (zCodeNeg d) hcn'
    have hsum_neg : (le (fstT c) (sndT c) :: Γ) ⊢[PRAAx]
        zCodeEq (zCodeAdd (zCodeNeg c) (zCodeNeg d)) (zCodeNeg (zCodeAdd c d)) := by
      have h1 := fst_pair (Γ := le (fstT c) (sndT c) :: Γ) (fstT (zCodeNeg c) + fstT (zCodeNeg d)) (sndT (zCodeNeg c) + sndT (zCodeNeg d))
      have h2 := snd_pair (Γ := le (fstT c) (sndT c) :: Γ) (fstT (zCodeNeg c) + fstT (zCodeNeg d)) (sndT (zCodeNeg c) + sndT (zCodeNeg d))
      have hfnc := fst_pair (Γ := le (fstT c) (sndT c) :: Γ) (sndT c) (fstT c)
      have hsnc := snd_pair (Γ := le (fstT c) (sndT c) :: Γ) (sndT c) (fstT c)
      have hfnd := fst_pair (Γ := le (fstT c) (sndT c) :: Γ) (sndT d) (fstT d)
      have hsnd := snd_pair (Γ := le (fstT c) (sndT c) :: Γ) (sndT d) (fstT d)
      have hfp := fst_pair (Γ := le (fstT c) (sndT c) :: Γ) (sndT (zCodeAdd c d)) (fstT (zCodeAdd c d))
      have hsp := snd_pair (Γ := le (fstT c) (sndT c) :: Γ) (sndT (zCodeAdd c d)) (fstT (zCodeAdd c d))
      have hfa := fst_pair (Γ := le (fstT c) (sndT c) :: Γ) (fstT c + fstT d) (sndT c + sndT d)
      have hsa := snd_pair (Γ := le (fstT c) (sndT c) :: Γ) (fstT c + fstT d) (sndT c + sndT d)
      have hl := h1.eqTrans (congrAdd hfnc hfnd)
      have hr := hsp.eqTrans hfa
      have hl' := h2.eqTrans (congrAdd hsnc hsnd)
      have hr' := hfp.eqTrans hsa
      exact (congrAdd hl hr).eqTrans (congrAdd hr' hl').eqSymm
    have hcd_neg := ((zCodeAbs_congr hsum_neg).eqTrans (zCodeAbs_neg (zCodeAdd c d))).eqSymm
    have hc_neg := (zCodeAbs_neg (Γ := le (fstT c) (sndT c) :: Γ) c).eqSymm
    have hd_neg := (zCodeAbs_neg (Γ := le (fstT c) (sndT c) :: Γ) d).eqSymm
    ipra_cases hcases as [h1, hrest] with [hcd_neg, hc_neg, hd_neg]
    · exact .orI₁ (hcd_neg.eqTrans (h1.eqTrans (congrAdd hc_neg.eqSymm hd_neg.eqSymm)))
    · ipra_cases hrest as [h2, h3] with [hcd_neg, hc_neg, hd_neg]
      · exact .orI₂ (.orI₁ ((congrAdd hcd_neg hd_neg).eqTrans (h2.eqTrans hc_neg.eqSymm)))
      · exact .orI₂ (.orI₂ ((congrAdd hcd_neg hc_neg).eqTrans (h3.eqTrans hd_neg.eqSymm)))

/-- Extended `p`-adic valuation `v_p(|c|) ∈ ℚ≥0 ∪ {∞}` for a coded integer `c`. -/
def zPadicExtVal (p c : PTm n) : PTm n :=
  padicExtVal p (zCodeAbs c)

@[simp] theorem subst_zPadicExtVal {k : ℕ} (σ : Fin n → PTm k) (p c : PTm n) :
    Syn.subst σ (zPadicExtVal p c) = zPadicExtVal (Syn.subst σ p) (Syn.subst σ c) := by
  simp only [zPadicExtVal, subst_padicExtVal, subst_zCodeAbs]

private theorem congrZPadicExtVal {p p' c c' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hc : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] zPadicExtVal p c ≐ zPadicExtVal p' c' := by
  ipra_congr (zPadicExtVal (var 0) (var 1) : PTm 2) with [hp, hc]

theorem zPadicExtVal_congr (p : PTm n) {c d : PTm n} (h : Γ ⊢[PRAAx] zCodeEq c d) :
    Γ ⊢[PRAAx] zPadicExtVal p c ≐ zPadicExtVal p d :=
  padicExtVal_congr p (zCodeAbs_congr h)

theorem zPadicExtVal_isInf {p c : PTm n} (h : Γ ⊢[PRAAx] zCodeEq c zCodeZero) :
    Γ ⊢[PRAAx] valIsInf (zPadicExtVal p c) :=
  padicExtVal_isInf ((zCodeAbs_zero_iff c).andE₁.impE h)

theorem zPadicExtVal_isFin_elim {p c : PTm n} (h : Γ ⊢[PRAAx] valIsFin (zPadicExtVal p c)) :
    Γ ⊢[PRAAx] le one (zCodeAbs c) :=
  padicExtVal_isFin_elim h

theorem zPadicExtVal_isFin_of_pos {p c : PTm n} (h : Γ ⊢[PRAAx] le one (zCodeAbs c)) :
    Γ ⊢[PRAAx] valIsFin (zPadicExtVal p c) :=
  padicExtVal_isFin h

theorem zPadicExtVal_neg (p c : PTm n) :
    Γ ⊢[PRAAx] zPadicExtVal p (zCodeNeg c) ≐ zPadicExtVal p c :=
  padicExtVal_congr p (zCodeAbs_neg c)

theorem zPadicExtVal_ofNat (p a : PTm n) :
    Γ ⊢[PRAAx] zPadicExtVal p (zCodeOfNat a) ≐ padicExtVal p a :=
  padicExtVal_congr p (zCodeAbs_ofNat a)

theorem zPadicExtVal_mul {p : PTm n} (c d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] valEq (zPadicExtVal p (zCodeMul c d))
      (valAdd (zPadicExtVal p c) (zPadicExtVal p d)) :=
  valEq_trans (valEq_of_eq (padicExtVal_congr p (zCodeAbs_mul c d)))
    (padicExtVal_mul (zCodeAbs c) (zCodeAbs d) hp)

theorem zPadicExtVal_pow {p : PTm n} (c k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] valEq (zPadicExtVal p (zCodePow c k)) (valNatMul k (zPadicExtVal p c)) :=
  valEq_trans (valEq_of_eq (padicExtVal_congr p (zCodeAbs_pow c k)))
    (padicExtVal_pw (zCodeAbs c) k hp)

private theorem padicExtVal_add_sub_ge {p : PTm n} (x y z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hxy : Γ ⊢[PRAAx] x + y ≐ z) :
    Γ ⊢[PRAAx] valLE (valMin (padicExtVal p z) (padicExtVal p y)) (padicExtVal p x) := by
  ipra_cases (zero_or_succ x) as [hx0, hxs] with [hp, hxy]
  · exact valLE_inf_right _ (padicExtVal_isInf hx0)
  · ipra_cases (zero_or_succ y) as [hy0, hys] with [hp, hxy, hxs]
    · have hxz : _ ⊢[PRAAx] z ≐ x := hxy.eqSymm.eqTrans ((congrAdd (.eqRefl x) hy0).eqTrans (add_zero x))
      have hmin := valEq_of_eq (valMin_inf_right (padicExtVal p z) (padicExtVal_isInf (p := p) hy0))
      exact valLE_congr (valEq_symm hmin) (valEq_of_eq (padicExtVal_congr p hxz)) (valLE_refl (padicExtVal p z))
    · ipra_cases (zero_or_succ z) as [hz0, hzs] with [hp, hxy, hxs, hys]
      · have hx1 := Order.zero_lt_of_eq_succ hxs
        have hsum_pos := gvs_add_eq_succ_pred_left hx1 y
        exact .botE _ (lt_irrefl zero Fm.bot (le_congr (.eqRefl one) (hxy.eqTrans hz0) hsum_pos))
      · have hx1 := Order.zero_lt_of_eq_succ hxs
        have hy1 := Order.zero_lt_of_eq_succ hys
        have hz1 := Order.zero_lt_of_eq_succ hzs
        have hpx := padicExtVal_pos p hx1
        have hpy := padicExtVal_pos p hy1
        have hpz := padicExtVal_pos p hz1
        have hp1 := le_trans Common.one_le_two hp
        have hp_succ := Common.pos_of_one_le hp1
        ipra_cases (valLE_or_valLT (padicExtVal p z) (padicExtVal p y)) as [hle_zy, hlt_yz]
            with [hp, hp_succ, hxy, hxs, hpx, hpy, hpz]
        · have hnat_le := valLE_valFin_elim (le_refl one) (le_refl one)
            (valLE_congr (valEq_of_eq hpz) (valEq_of_eq hpy) hle_zy)
          have hle_vzy : _ ⊢[PRAAx] le (val p z) (val p y) :=
            le_congr (Common.mul_one_right _) (Common.mul_one_right _) hnat_le
          have hpw_pos := pw_pos' hp_succ (val p z)
          have hdvd_z := dvd_of_le_val hp (le_refl (val p z))
          have hdvd_y := dvd_of_le_val hp hle_vzy
          have hdvd_sum := dvd_congr hxy.eqSymm hdvd_z
          have hd1_z := dvd_congr_left hpw_pos hdvd_sum
          have hd2_z := dvd_congr_left hpw_pos hdvd_y
          have hdvd_x := dvd_congr_left hpw_pos.eqSymm (dvd_sub hd1_z hd2_z)
          have hle_vx := le_val_of_dvd hp hxs hdvd_x
          have hmin := valMin_eq_left hle_zy
          have hval_le := valLE_valFin (val p z) one (val p x) one (le_refl one) (le_refl one)
            (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm hle_vx)
          exact valLE_congr (valEq_symm (valEq_of_eq (hmin.eqTrans hpz))) (valEq_symm (valEq_of_eq hpx)) hval_le
        · have hnat_lt := valLT_valFin_elim (le_refl one) (le_refl one)
            (valLT_congr (valEq_of_eq hpy) (valEq_of_eq hpz) hlt_yz)
          have hlt_vyz : _ ⊢[PRAAx] lt (val p y) (val p z) :=
            lt_congr (Common.mul_one_right _) (Common.mul_one_right _) hnat_lt
          have hpw_pos := pw_pos' hp_succ (val p y)
          have hdvd_y := dvd_of_le_val hp (le_refl (val p y))
          have hdvd_z := dvd_of_le_val hp (le_of_lt hlt_vyz)
          have hdvd_sum := dvd_congr hxy.eqSymm hdvd_z
          have hd1_y := dvd_congr_left hpw_pos hdvd_sum
          have hd2_y := dvd_congr_left hpw_pos hdvd_y
          have hdvd_x := dvd_congr_left hpw_pos.eqSymm (dvd_sub hd1_y hd2_y)
          have hle_vx := le_val_of_dvd hp hxs hdvd_x
          have hmin := valMin_eq_right hlt_yz
          have hval_le := valLE_valFin (val p y) one (val p x) one (le_refl one) (le_refl one)
            (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm hle_vx)
          exact valLE_congr (valEq_symm (valEq_of_eq (hmin.eqTrans hpy))) (valEq_symm (valEq_of_eq hpx)) hval_le

theorem zPadicExtVal_add_ge {p : PTm n} (c d : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] valLE (valMin (zPadicExtVal p c) (zPadicExtVal p d)) (zPadicExtVal p (zCodeAdd c d)) := by
  ipra_cases (zCodeAbs_add_cases c d) as [hc1, hrest] with [hp]
  · exact valLE_congr (valEq_refl _) (valEq_of_eq (padicExtVal_congr p hc1).eqSymm)
      (padicExtVal_add_ge (zCodeAbs c) (zCodeAbs d) hp)
  · ipra_cases hrest as [hc2, hc3] with [hp]
    · exact padicExtVal_add_sub_ge (zCodeAbs (zCodeAdd c d)) (zCodeAbs d) (zCodeAbs c) hp hc2
    · have hge := padicExtVal_add_sub_ge (zCodeAbs (zCodeAdd c d)) (zCodeAbs c) (zCodeAbs d) hp hc3
      exact valLE_congr (valMin_comm (zPadicExtVal p d) (zPadicExtVal p c)) (valEq_refl _) hge

theorem zPadicExtVal_add_eq {p : PTm n} (c d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hlt : Γ ⊢[PRAAx] valLT (zPadicExtVal p c) (zPadicExtVal p d)) :
    Γ ⊢[PRAAx] valEq (zPadicExtVal p (zCodeAdd c d)) (zPadicExtVal p c) := by
  have hp2 := gvs_prime_ge_two hp
  have hc1 := padicExtVal_isFin_elim (valIsFin_of_valLT hlt)
  ipra_cases (zCodeAbs_add_cases c d) as [hc_sum, hrest] with [hp, hp2, hlt, hc1]
  · have hpos := padicExtVal_add_eq (zCodeAbs c) (zCodeAbs d) hp hlt
    exact valEq_trans (valEq_of_eq (padicExtVal_congr p hc_sum)) hpos
  · ipra_cases hrest as [hc2, hc3] with [hp, hp2, hlt, hc1]
    · ipra_cases (zero_or_succ (zCodeAbs (zCodeAdd c d))) as [hz0, hzs] with [hp, hp2, hlt, hc1, hc2]
      · have heq : _ ⊢[PRAAx] zCodeAbs d ≐ zCodeAbs c :=
          ((congrAdd hz0 (.eqRefl _)).eqTrans (zero_add _)).eqSymm.eqTrans hc2
        have hbot := valLT_congr (valEq_refl _) (valEq_of_eq (padicExtVal_congr p heq)) hlt
        exact .botE _ (valLE_and_valLT_absurd (valLE_refl _) hbot)
      · have _ := Order.zero_lt_of_eq_succ hzs
        ipra_cases (valLE_or_valLT (padicExtVal p (zCodeAbs d)) (padicExtVal p (zCodeAbs (zCodeAdd c d))))
            as [hle_d_cd, hlt_cd_d] with [hp, hp2, hlt, hc2]
        · have hmin_d := valEq_symm (valMin_valEq_right hle_d_cd)
          have hle_dc := valLE_trans hmin_d.andE₁ (valLE_congr (valEq_refl _)
            (valEq_of_eq (padicExtVal_congr p hc2))
            (padicExtVal_add_ge (zCodeAbs (zCodeAdd c d)) (zCodeAbs d) hp2))
          exact .botE _ (valLE_and_valLT_absurd hle_dc hlt)
        · have heq_sum := padicExtVal_add_eq (zCodeAbs (zCodeAdd c d)) (zCodeAbs d) hp hlt_cd_d
          exact valEq_trans (valEq_symm heq_sum) (valEq_of_eq (padicExtVal_congr p hc2))
    · ipra_cases (zero_or_succ (zCodeAbs (zCodeAdd c d))) as [hz0, hzs] with [hp, hp2, hlt, hc1, hc3]
      · have heq : _ ⊢[PRAAx] zCodeAbs c ≐ zCodeAbs d :=
          ((congrAdd hz0 (.eqRefl _)).eqTrans (zero_add _)).eqSymm.eqTrans hc3
        have hbot := valLT_congr (valEq_of_eq (padicExtVal_congr p heq)) (valEq_refl _) hlt
        exact .botE _ (valLE_and_valLT_absurd (valLE_refl _) hbot)
      · have _ := Order.zero_lt_of_eq_succ hzs
        ipra_cases (valLE_or_valLT (zPadicExtVal p c) (zPadicExtVal p (zCodeAdd c d)))
            as [hle_c_cd, hlt_cd_c] with [hp, hlt, hc3]
        · ipra_cases (valLE_or_valLT (zPadicExtVal p (zCodeAdd c d)) (zPadicExtVal p c))
              as [hle_cd_c, hlt_c_cd] with [hp, hlt, hc3, hle_c_cd]
          · exact .andI hle_cd_c hle_c_cd
          · have heq_sum := padicExtVal_add_eq (zCodeAbs c) (zCodeAbs (zCodeAdd c d)) hp hlt_c_cd
            have heq_d := valEq_trans (valEq_of_eq (padicExtVal_congr p (hc3.eqSymm.eqTrans (add_comm _ _))))
              heq_sum
            exact .botE _ (valLE_and_valLT_absurd heq_d.andE₁ hlt)
        · have heq_sum := padicExtVal_add_eq (zCodeAbs (zCodeAdd c d)) (zCodeAbs c) hp hlt_cd_c
          have heq_d := valEq_trans (valEq_of_eq (padicExtVal_congr p hc3.eqSymm)) heq_sum
          exact .botE _ (valLE_and_valLT_absurd heq_d.andE₁ (valLT_trans hlt_cd_c hlt))

/-- Closed `PTm 2` body evaluating `zPadicExtVal p (f(i, x))` packed with `⟨p, x⟩`. -/
def zCoeffValBody (f : PTm 2) : PTm 2 :=
  zPadicExtVal (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))

@[simp] theorem zCoeffValBody_eval (f : PTm 2) (i p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (zCoeffValBody f) i (pairT p x) ≐ zPadicExtVal p (inst2 f i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT p x] (zCoeffValBody f) ≐ zPadicExtVal p (inst2 f i x)
  rw [zCoeffValBody]
  simp only [subst_zPadicExtVal, subst_inst2, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, subst_fstT, subst_sndT]
  ipra_congr (zPadicExtVal (var 0) (inst2 f (var 1) (var 2)) : PTm 3)
    with [fst_pair p x, .eqRefl i, snd_pair p x]

private def zSumStep (f : PTm 2) : PTm 3 :=
  zCodeAdd (var 1) (inst2 f (var 0) (var 2))

/-- Bounded integer sum `∑_{i < m} f(i, x)` over coded integers. -/
def zSum (f : PTm 2) (m x : PTm n) : PTm n :=
  ap2 (rec2 zCodeZero (zSumStep f)) m x

@[simp] theorem subst_zSum {k : ℕ} (σ : Fin n → PTm k) (f : PTm 2) (m x : PTm n) :
    Syn.subst σ (zSum f m x) = zSum f (Syn.subst σ m) (Syn.subst σ x) := by
  simp [zSum, subst_ap2]

private theorem congrZSum (f : PTm 2) {m m' x x' : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ m') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] zSum f m x ≐ zSum f m' x' := by
  ipra_congr (zSum f (var 0) (var 1) : PTm 2) with [hm, hx]

theorem zSum_zero (f : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] zSum f zero x ≐ zCodeZero := by
  simpa [zSum, subst_zCodeZero] using rec2_zero (Γ := Γ) zCodeZero (zSumStep f) x

theorem zSum_succ (f : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] zSum f (succ k) x ≐ zCodeAdd (zSum f k x) (inst2 f k x) := by
  have h := rec2_succ (Γ := Γ) zCodeZero (zSumStep f) k x
  simp only [zSumStep, subst_zCodeAdd, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h

theorem zPadicExtVal_zSum_ge (f : PTm 2) (p m x : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] valLE (valMinOver (zCoeffValBody f) m (pairT p x)) (zPadicExtVal p (zSum f m x)) := by
  ipra_induct m using [subst_valLE, subst_valMinOver, subst_pairT, subst_zPadicExtVal, subst_zSum]
  · have hinf0 : Γ ⊢[PRAAx] valIsInf (zPadicExtVal p (zSum f zero x)) :=
      zPadicExtVal_isInf (congrAdd (congrFst (zSum_zero f x)) (congrSnd (zSum_zero f x)).eqSymm)
    exact valLE_inf_right _ hinf0
  · ipra_step [ih] with [hp] using [subst_le, subst_valLE, subst_valMinOver, subst_pairT,
      subst_zPadicExtVal, subst_zSum, gvs_subst_up_shift]
    ipra_scope k sh Δ shifting [p, x]
    have hstep := zPadicExtVal_add_ge (zSum f k x') (inst2 f k x') hp
    have hsum_eq := congrZPadicExtVal (Γ := Δ) (.eqRefl p') (zSum_succ f k x')
    have hmono := valMin_mono ih (gvs_valLE_of_eq (zCoeffValBody_eval f k p' x'))
    exact valLE_congr (valEq_symm (valEq_of_eq (valMinOver_succ (zCoeffValBody f) k (pairT p' x'))))
      (valEq_of_eq hsum_eq.eqSymm) (valLE_trans hmono hstep)

theorem zPadicExtVal_zSum_unique (f : PTm 2) {j m : PTm n} (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j m)
    (hstrict : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      valLT (zPadicExtVal (Syn.shift p) (inst2 f (Syn.shift j) (Syn.shift x)))
            (zPadicExtVal (Syn.shift p) (inst2 f (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] valEq (zPadicExtVal p (zSum f m x)) (zPadicExtVal p (inst2 f j x)) := by
  have hp2 := gvs_prime_ge_two hp
  have himp : Γ ⊢[PRAAx] lt j m ⟶
      valEq (zPadicExtVal p (zSum f m x)) (zPadicExtVal p (inst2 f j x)) := by
    ipra_induct_upto m using [subst_lt, subst_valEq, subst_zPadicExtVal, subst_zSum,
      subst_inst2, gvs_subst_up_shift]
    · exact .impI (lt_zero_absurd _ Prf.hyp0)
    · ipra_step [ih, hk] with [hp, hp2, hstrict] using [subst_lt, gvs_subst_neg, Fm.subst_eq,
        subst_valLT, subst_valEq, subst_zPadicExtVal, subst_zSum, subst_inst2,
        gvs_subst_prime, gvs_subst_up_shift, gvs_subst_up_shift']
      ipra_scope k sh Δ shifting [j, p, x, m]
      refine .impI ?_
      refine gvs_with_hyp0 fun hj_lt_succ => ?_
      have hsum_s := congrZPadicExtVal (Γ := lt j' (succ k) :: Δ) (.eqRefl p') (zSum_succ f k x')
      have ih_w := (Prf.andI hj_lt_succ ih.wk).andE₂
      have hk_w := (Prf.andI hj_lt_succ hk.wk).andE₂
      have hp_w := (Prf.andI hj_lt_succ hp.wk).andE₂
      have hp2_w := (Prf.andI hj_lt_succ hp2.wk).andE₂
      have hstrict_w := (Prf.andI hj_lt_succ hstrict.wk).andE₂
      ipra_cases (Order.lt_succ_cases hj_lt_succ) as [hj_lt, hj_eq]
          with [ih_w, hk_w, hsum_s, hp_w, hp2_w, hstrict_w]
      · have ih_k := ih_w.impE hj_lt
        have hne_k : (lt j' k :: lt j' (succ k) :: Δ) ⊢[PRAAx] neg (k ≐ j') :=
          Prf.impI (gvs_with_hyp0 fun hkeq =>
            lt_irrefl k Fm.bot (lt_congr (Prf.eqSymm hkeq) (.eqRefl k) (Prf.wk hj_lt)))
        have hinst_k : (lt j' k :: lt j' (succ k) :: Δ) ⊢[PRAAx] lt k m' ⟶ neg (k ≐ j') ⟶
            valLT (zPadicExtVal p' (inst2 f j' x')) (zPadicExtVal p' (inst2 f k x')) := by
          dsimp only [j', p', x', m', sh, Syn.shift] at hstrict_w ⊢
          simpa only [Fm.subst_imp, subst_lt, gvs_subst_neg, Fm.subst_eq, subst_valLT,
            subst_zPadicExtVal, subst_inst2, Syn.subst_var, Syn.inst_zero,
            gvs_subst_inst_shift, Syn.shift] using Prf.allE k hstrict_w
        have hlt_jk := (hinst_k.impE hk_w).impE hne_k
        have hlt_sum := valLT_congr (valEq_symm ih_k) (valEq_refl _) hlt_jk
        have hadd_eq := zPadicExtVal_add_eq (zSum f k x') (inst2 f k x') hp_w hlt_sum
        exact valEq_trans (valEq_of_eq hsum_s) (valEq_trans hadd_eq ih_k)
      · have hmin_ge := zPadicExtVal_zSum_ge f p' k x' hp2_w
        have hlt_all : ((j' ≐ k) :: lt j' (succ k) :: Δ) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
            valLT (Syn.shift (zPadicExtVal p' (inst2 f k x')))
                  (inst2 (zCoeffValBody f) (var 0) (Syn.shift (pairT p' x')))) := by
          simp only [Syn.shift, subst_zPadicExtVal, subst_inst2, subst_pairT]
          refine .allI (.impI ?_)
          have hi : (lt (var 0) (Syn.shift k) :: List.map Fm.shift ((j' ≐ k) :: lt j' (succ k) :: Δ)) ⊢[PRAAx]
              lt (var 0) (Syn.shift k) := Prf.hyp0
          have hk_s : (lt (var 0) (Syn.shift k) :: List.map Fm.shift ((j' ≐ k) :: lt j' (succ k) :: Δ)) ⊢[PRAAx]
              lt (Syn.shift k) (Syn.shift m') :=
            gvs_cast_fm (by simp only [Fm.shift, Syn.shift, subst_lt]; rfl) hk_w.shift.wk
          have hj_eq_s : (lt (var 0) (Syn.shift k) :: List.map Fm.shift ((j' ≐ k) :: lt j' (succ k) :: Δ)) ⊢[PRAAx]
              Syn.shift j' ≐ Syn.shift k :=
            gvs_cast_fm (by simp only [Fm.shift, Syn.shift, Fm.subst_eq]; rfl) hj_eq.shift.wk
          have him := gvs_lt_trans hi hk_s
          have hlt_st := (hstrict_w.allOpen.wk.impE him).impE (.impI (gvs_with_hyp0 fun hveq =>
            lt_irrefl (Syn.shift k) _ (lt_congr (hveq.eqTrans hj_eq_s.wk) (.eqRefl (Syn.shift k)) hi.wk)))
          have hleft := congrZPadicExtVal (.eqRefl (Syn.shift p'))
            (congrInst2 f hj_eq_s.eqSymm (.eqRefl (Syn.shift x')))
          exact valLT_congr (valEq_of_eq hleft.eqSymm)
            (valEq_of_eq (zCoeffValBody_eval f (var 0) (Syn.shift p') (Syn.shift x')).eqSymm) hlt_st
        ipra_cases (zero_or_succ k) as [hk0, hks] with [hj_eq, hsum_s, hp_w, hmin_ge, hlt_all]
        · have hz_eq := (congrZSum f hk0 (.eqRefl x')).eqTrans (zSum_zero f x')
          have h1 : ((k ≐ zero) :: (j' ≐ k) :: lt j' (succ k) :: Δ) ⊢[PRAAx]
              ZT.eq (zDecode (zSum f k x')) (zDecode zCodeZero) :=
            congrAdd (congrFst hz_eq) (congrSnd hz_eq).eqSymm
          have h2 := congrInst2 f hj_eq.eqSymm (.eqRefl x')
          have h2_zt : ((k ≐ zero) :: (j' ≐ k) :: lt j' (succ k) :: Δ) ⊢[PRAAx]
              ZT.eq (zDecode (inst2 f k x')) (zDecode (inst2 f j' x')) :=
            congrAdd (congrFst h2) (congrSnd h2).eqSymm
          have hcd_eq : ((k ≐ zero) :: (j' ≐ k) :: lt j' (succ k) :: Δ) ⊢[PRAAx]
              zCodeEq (zCodeAdd (zSum f k x') (inst2 f k x')) (inst2 f j' x') :=
            ZT.derive (by
              rw [zCodeAdd, zDecode_pairT_toZ]
              have hzt1 := ZT.toZ_eq h1
              have hzt2 : ZT.toZ ((k ≐ zero) :: (j' ≐ k) :: lt j' (succ k) :: Δ) (zDecode zCodeZero) = 0 := by
                rw [zCodeZero, zDecode_pairT_toZ]; simp [ZT.toZ]
              have hzt3 := ZT.toZ_eq h2_zt
              have hadd : ZT.toZ ((k ≐ zero) :: (j' ≐ k) :: lt j' (succ k) :: Δ)
                  ⟨fstT (zSum f k x') + fstT (inst2 f k x'),
                   sndT (zSum f k x') + sndT (inst2 f k x')⟩ =
                  ZT.toZ ((k ≐ zero) :: (j' ≐ k) :: lt j' (succ k) :: Δ) (zDecode (zSum f k x')) +
                    ZT.toZ ((k ≐ zero) :: (j' ≐ k) :: lt j' (succ k) :: Δ) (zDecode (inst2 f k x')) := by
                simp only [zDecode, ZT.toZ, Q.mk_add, map_add]; ring
              rw [hadd, hzt1, hzt2, hzt3]; ring)
          exact valEq_of_eq (hsum_s.eqTrans (zPadicExtVal_congr p' hcd_eq))
        · have hk1 := Order.zero_lt_of_eq_succ hks
          have hmin_lt := valMinOver_lt_of_all (zCoeffValBody f) (pairT p' x') hk1 hlt_all
          have hlt_sum := valLT_of_lt_of_le hmin_lt hmin_ge
          have hadd_eq := zPadicExtVal_add_eq (inst2 f k x') (zSum f k x') hp_w hlt_sum
          have hcomm_eq : ((k ≐ succ (pred k)) :: (j' ≐ k) :: lt j' (succ k) :: Δ) ⊢[PRAAx]
              zCodeEq (zCodeAdd (zSum f k x') (inst2 f k x'))
                (zCodeAdd (inst2 f k x') (zSum f k x')) :=
            ZT.derive (by
              simp only [zCodeAdd]
              rw [zDecode_pairT_toZ, zDecode_pairT_toZ]
              simp only [ZT.toZ, Q.mk_add, map_add]; ring)
          have hkj := congrInst2 f hj_eq.eqSymm (.eqRefl x')
          exact valEq_trans (valEq_of_eq (hsum_s.eqTrans (zPadicExtVal_congr p' hcomm_eq)))
            (valEq_trans hadd_eq (valEq_of_eq (congrZPadicExtVal (.eqRefl p') hkj)))
  exact himp.impE hj

/-- Monomial evaluation term `f(i, x) * z^i`. -/
def zPolyTermBody (f : PTm 2) : PTm 2 :=
  zCodeMul (inst2 f (var 0) (fstT (var 1))) (zCodePow (sndT (var 1)) (var 0))

/-- Polynomial evaluation `∑_{i < m} f(i, x) * z^i` at coded integer `z`. -/
def zPolyEval (f : PTm 2) (m x z : PTm n) : PTm n :=
  zSum (zPolyTermBody f) m (pairT x z)

@[simp] theorem subst_zPolyEval {k : ℕ} (σ : Fin n → PTm k) (f : PTm 2) (m x z : PTm n) :
    Syn.subst σ (zPolyEval f m x z) =
      zPolyEval f (Syn.subst σ m) (Syn.subst σ x) (Syn.subst σ z) := by
  simp only [zPolyEval, subst_zSum, subst_pairT]

theorem zPolyTermBody_eval (f : PTm 2) (i x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (zPolyTermBody f) i (pairT x z) ≐
      zCodeMul (inst2 f i x) (zCodePow z i) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT x z] (zPolyTermBody f) ≐
    zCodeMul (inst2 f i x) (zCodePow z i)
  rw [zPolyTermBody]
  simp only [subst_zCodeMul, subst_inst2, subst_zCodePow, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, subst_fstT, subst_sndT]
  ipra_congr (zCodeMul (inst2 f (var 0) (var 1)) (zCodePow (var 2) (var 0)) : PTm 3)
    with [.eqRefl i, fst_pair x z, snd_pair x z]

private theorem zPolyTerm_padic_eq (f : PTm 2) (i p x z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] le one (zCodeAbs z)) :
    Γ ⊢[PRAAx] valEq (zPadicExtVal p (inst2 (zPolyTermBody f) i (pairT x z)))
      (gaussWeight (zCoeffValBody f) i (pairT p x) (val p (zCodeAbs z)) one) := by
  have h0 := congrZPadicExtVal (Γ := Γ) (.eqRefl p) (zPolyTermBody_eval f i x z)
  have hmul := valEq_trans (valEq_of_eq h0) (zPadicExtVal_mul (inst2 f i x) (zCodePow z i) hp)
  have hpow := zPadicExtVal_pow z i hp
  have hz_pos : Γ ⊢[PRAAx] valEq (zPadicExtVal p z) (valFin (val p (zCodeAbs z)) one) :=
    valEq_of_eq (padicExtVal_pos p hz)
  have hnat := valEq_trans hpow (valNatMul_congr i hz_pos)
  have hfin := valEq_trans hnat (valNatMul_valFin i (val p (zCodeAbs z)) (le_refl one))
  exact valEq_trans hmul (valAdd_congr (valEq_symm (valEq_of_eq (zCoeffValBody_eval f i p x))) hfin)

theorem zPolyEval_padic_ge (f : PTm 2) (p m x z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] le one (zCodeAbs z)) :
    Γ ⊢[PRAAx] valLE (gaussVal (zCoeffValBody f) m (pairT p x) (val p (zCodeAbs z)) one)
      (zPadicExtVal p (zPolyEval f m x z)) := by
  have hp2 := gvs_prime_ge_two hp
  refine gauss_specialize_ge (zCoeffValBody f) (zCoeffValBody (zPolyTermBody f))
    (pairT p x) (pairT p (pairT x z)) (zPadicExtVal p (zPolyEval f m x z)) (val p (zCodeAbs z)) one ?_ ?_
  · ipra_enter [hi] with [hp, hz] using [subst_valLE, subst_gaussWeight, subst_inst2,
      subst_pairT, subst_val, subst_zCodeAbs, subst_le, gvs_subst_prime,
      gvs_subst_up_shift, gvs_subst_up_shift']
    have ht := zPolyTerm_padic_eq f (var 0) (Syn.shift p) (Syn.shift x) (Syn.shift z) hp hz
    exact (valEq_trans (valEq_symm ht)
      (valEq_symm (valEq_of_eq (zCoeffValBody_eval (zPolyTermBody f) (var 0)
        (Syn.shift p) (pairT (Syn.shift x) (Syn.shift z)))))).andE₁
  · exact zPadicExtVal_zSum_ge (zPolyTermBody f) p m (pairT x z) hp2

theorem zPolyEval_padic_eq_of_unique (f : PTm 2) {j m : PTm n} (p x z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] le one (zCodeAbs z))
    (hj : Γ ⊢[PRAAx] lt j m)
    (hstrict : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      valLT (gaussWeight (zCoeffValBody f) (Syn.shift j) (pairT (Syn.shift p) (Syn.shift x))
              (val (Syn.shift p) (zCodeAbs (Syn.shift z))) one)
            (gaussWeight (zCoeffValBody f) (var 0) (pairT (Syn.shift p) (Syn.shift x))
              (val (Syn.shift p) (zCodeAbs (Syn.shift z))) one))) :
    Γ ⊢[PRAAx] valEq (zPadicExtVal p (zPolyEval f m x z))
      (gaussVal (zCoeffValBody f) m (pairT p x) (val p (zCodeAbs z)) one) := by
  have hstrict' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      valLT (gaussWeight (zCoeffValBody f) (Syn.shift j) (Syn.shift (pairT p x))
              (Syn.shift (val p (zCodeAbs z))) (Syn.shift one))
            (gaussWeight (zCoeffValBody f) (var 0) (Syn.shift (pairT p x))
              (Syn.shift (val p (zCodeAbs z))) (Syn.shift one))) := by
    simpa only [Syn.shift, subst_pairT, subst_val, subst_zCodeAbs, one, PTm.subst_succ, PTm.subst_zero] using hstrict
  have hun := gaussVal_unique_min_eq (zCoeffValBody f) (pairT p x) (val p (zCodeAbs z)) one hj hstrict'
  have hsum : Γ ⊢[PRAAx] valEq (zPadicExtVal p (zPolyEval f m x z))
      (zPadicExtVal p (inst2 (zPolyTermBody f) j (pairT x z))) := by
    refine zPadicExtVal_zSum_unique (zPolyTermBody f) p (pairT x z) hp hj ?_
    ipra_enter [hi] with [hp, hz] using [subst_valLT, subst_zPadicExtVal, subst_inst2,
      subst_pairT, subst_le, subst_zCodeAbs, gvs_subst_prime,
      gvs_subst_up_shift, gvs_subst_up_shift']
    refine .impI ?_
    refine gvs_with_hyp0 fun hne => ?_
    have hst := (hstrict.allOpen.wk.wk.impE hi.wk).impE hne
    exact valLT_congr
      (valEq_symm (zPolyTerm_padic_eq f (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z) hp.wk hz.wk))
      (valEq_symm (zPolyTerm_padic_eq f (var 0) (Syn.shift p) (Syn.shift x) (Syn.shift z) hp.wk hz.wk))
      hst
  have hj_wt := zPolyTerm_padic_eq f j p x z hp hz
  exact valEq_trans hsum (valEq_trans hj_wt (valEq_symm hun.andE₁))

theorem zPolyEval_root_slope_break (f : PTm 2) {m : PTm n} (p x z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] le one (zCodeAbs z))
    (hroot : Γ ⊢[PRAAx] zCodeEq (zPolyEval f m x z) zCodeZero)
    (hfin : Γ ⊢[PRAAx] valIsFin (gaussVal (zCoeffValBody f) m (pairT p x) (val p (zCodeAbs z)) one)) :
    Γ ⊢[PRAAx] le one (gaussSegLen (zCoeffValBody f) m (pairT p x) (val p (zCodeAbs z)) one) := by
  refine gauss_root_implies_slope_break (zCoeffValBody f) (zCoeffValBody (zPolyTermBody f))
    (pairT p x) (pairT p (pairT x z)) (zPadicExtVal p (zPolyEval f m x z))
    (val p (zCodeAbs z)) one (zPadicExtVal_isInf hroot) hfin ?_ ?_
  · ipra_enter [hi] with [hp, hz] using [subst_valEq, subst_inst2, subst_pairT,
      subst_gaussWeight, subst_val, subst_zCodeAbs, subst_le, gvs_subst_prime,
      gvs_subst_up_shift, gvs_subst_up_shift']
    exact valEq_trans
      (valEq_of_eq (zCoeffValBody_eval (zPolyTermBody f) (var 0) (Syn.shift p) (pairT (Syn.shift x) (Syn.shift z))))
      (zPolyTerm_padic_eq f (var 0) (Syn.shift p) (Syn.shift x) (Syn.shift z) hp hz)
  · ipra_enter [hi] with [hp] using [subst_valLT, subst_valEq, subst_inst2, subst_pairT,
      subst_zPadicExtVal, subst_zPolyEval, gvs_subst_prime, gvs_subst_up_shift, gvs_subst_up_shift']
    refine .impI ?_
    refine gvs_with_hyp0 fun hall => ?_
    refine valEq_trans
      (zPadicExtVal_zSum_unique (zPolyTermBody f) (Syn.shift p)
        (pairT (Syn.shift x) (Syn.shift z))
        (Prf.andI hall hp.wk).andE₂ (Prf.andI hall hi.wk).andE₂ ?_)
      (valEq_symm (valEq_of_eq (zCoeffValBody_eval (zPolyTermBody f) (var 0)
        (Syn.shift p) (pairT (Syn.shift x) (Syn.shift z)))))
    simp only [Syn.shift, subst_pairT, gvs_shift_var0]
    refine .allI (.impI (.impI ?_))
    exact valLT_congr
      (valEq_of_eq (zCoeffValBody_eval (zPolyTermBody f) (var 1 : PTm (n + 2))
        (Syn.shift (Syn.shift p)) (pairT (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift z)))))
      (valEq_of_eq (zCoeffValBody_eval (zPolyTermBody f) (var 0)
        (Syn.shift (Syn.shift p)) (pairT (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift z)))))
      ((hall.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0)

/-- Homogenized monomial term `f(i, x) * zNum^i * sDen^(pred m ∸ i)`. -/
def zPolyHomTermBody (f : PTm 2) : PTm 2 :=
  zCodeMul (inst2 f (var 0) (fstT (var 1)))
    (zCodeMul (zCodePow (fstT (sndT (var 1))) (var 0))
      (zCodePow (zCodeOfNat (fstT (sndT (sndT (var 1)))))
        (monus (pred (sndT (sndT (sndT (var 1))))) (var 0))))

/-- Homogenized polynomial evaluation `∑_{i < m} f(i, x) * zNum^i * sDen^(pred m ∸ i)`. -/
def zPolyHomEval (f : PTm 2) (m x zNum sDen : PTm n) : PTm n :=
  zSum (zPolyHomTermBody f) m (pairT x (pairT zNum (pairT sDen m)))

@[simp] theorem subst_zPolyHomEval {k : ℕ} (σ : Fin n → PTm k)
    (f : PTm 2) (m x zNum sDen : PTm n) :
    Syn.subst σ (zPolyHomEval f m x zNum sDen) =
      zPolyHomEval f (Syn.subst σ m) (Syn.subst σ x) (Syn.subst σ zNum) (Syn.subst σ sDen) := by
  simp only [zPolyHomEval, subst_zSum, subst_pairT]

theorem zPolyHomTermBody_eval (f : PTm 2) (i m x zNum sDen : PTm n) :
    Γ ⊢[PRAAx] inst2 (zPolyHomTermBody f) i (pairT x (pairT zNum (pairT sDen m))) ≐
      zCodeMul (inst2 f i x)
        (zCodeMul (zCodePow zNum i) (zCodePow (zCodeOfNat sDen) (monus (pred m) i))) := by
  change Γ ⊢[PRAAx]
    Syn.subst ![i, pairT x (pairT zNum (pairT sDen m))] (zPolyHomTermBody f) ≐
      zCodeMul (inst2 f i x)
        (zCodeMul (zCodePow zNum i) (zCodePow (zCodeOfNat sDen) (monus (pred m) i)))
  rw [zPolyHomTermBody]
  simp only [subst_zCodeMul, subst_inst2, subst_zCodePow, subst_zCodeOfNat,
    PTm.subst_monus, PTm.subst_pred, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, subst_fstT, subst_sndT]
  have hx := fst_pair (Γ := Γ) x (pairT zNum (pairT sDen m))
  have hs1 := snd_pair (Γ := Γ) x (pairT zNum (pairT sDen m))
  have hzn := (congrFst hs1).eqTrans (fst_pair zNum (pairT sDen m))
  have hs2 := (congrSnd hs1).eqTrans (snd_pair zNum (pairT sDen m))
  have hsd := (congrFst hs2).eqTrans (fst_pair sDen m)
  have hm := (congrSnd hs2).eqTrans (snd_pair sDen m)
  ipra_congr (zCodeMul (inst2 f (var 0) (var 1))
      (zCodeMul (zCodePow (var 2) (var 0))
        (zCodePow (zCodeOfNat (var 3)) (monus (pred (var 4)) (var 0)))) : PTm 5)
    with [.eqRefl i, hx, hzn, hsd, hm]

private theorem zPolyHomTerm_padic_eq (f : PTm 2) (i m p x zNum sDen : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] le one (zCodeAbs zNum))
    (hs1 : Γ ⊢[PRAAx] le one sDen) (hscop : Γ ⊢[PRAAx] val p sDen ≐ zero) :
    Γ ⊢[PRAAx] valEq (zPadicExtVal p (inst2 (zPolyHomTermBody f) i (pairT x (pairT zNum (pairT sDen m)))))
      (gaussWeight (zCoeffValBody f) i (pairT p x) (val p (zCodeAbs zNum)) one) := by
  have h0 := congrZPadicExtVal (Γ := Γ) (.eqRefl p) (zPolyHomTermBody_eval f i m x zNum sDen)
  have hmul1 := valEq_trans (valEq_of_eq h0) (zPadicExtVal_mul _ _ hp)
  have hmul2 := zPadicExtVal_mul (zCodePow zNum i) (zCodePow (zCodeOfNat sDen) (monus (pred m) i)) hp
  have hs_val0 : Γ ⊢[PRAAx] valEq (zPadicExtVal p (zCodeOfNat sDen)) valZero := by
    have hnat := valEq_of_eq (zPadicExtVal_ofNat (Γ := Γ) p sDen)
    have hpos := valEq_of_eq ((padicExtVal_pos p hs1).eqTrans
      (congrPairT (.eqRefl zero) (congrPairT hscop (.eqRefl (pred one)))))
    exact valEq_trans hnat hpos
  have hs_pow0 : Γ ⊢[PRAAx] valEq (zPadicExtVal p (zCodePow (zCodeOfNat sDen) (monus (pred m) i))) valZero := by
    have hpow := zPadicExtVal_pow (zCodeOfNat sDen) (monus (pred m) i) hp
    have hnat := valEq_trans hpow (valNatMul_congr _ hs_val0)
    exact valEq_trans hnat (gvs_valNatMul_zero_right _)
  have hmul2' := valEq_trans hmul2
    (valEq_trans (valAdd_congr (valEq_refl _) hs_pow0) (valAdd_zero_right _))
  have hz_pow := valEq_trans (zPadicExtVal_pow zNum i hp)
    (valNatMul_congr i (valEq_of_eq (padicExtVal_pos p hz)))
  have hz_fin := valEq_trans hz_pow (valNatMul_valFin i (val p (zCodeAbs zNum)) (le_refl one))
  exact valEq_trans hmul1 (valAdd_congr (valEq_symm (valEq_of_eq (zCoeffValBody_eval f i p x))) (valEq_trans hmul2' hz_fin))

theorem zPolyHomEval_padic_ge (f : PTm 2) (p m x zNum sDen : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] le one (zCodeAbs zNum))
    (hs1 : Γ ⊢[PRAAx] le one sDen) (hscop : Γ ⊢[PRAAx] val p sDen ≐ zero) :
    Γ ⊢[PRAAx] valLE (gaussVal (zCoeffValBody f) m (pairT p x) (val p (zCodeAbs zNum)) one)
      (zPadicExtVal p (zPolyHomEval f m x zNum sDen)) := by
  have hp2 := gvs_prime_ge_two hp
  refine gauss_specialize_ge (zCoeffValBody f) (zCoeffValBody (zPolyHomTermBody f))
    (pairT p x) (pairT p (pairT x (pairT zNum (pairT sDen m))))
    (zPadicExtVal p (zPolyHomEval f m x zNum sDen)) (val p (zCodeAbs zNum)) one ?_ ?_
  · ipra_enter [hi] with [hp, hz, hs1, hscop] using [subst_valLE, subst_gaussWeight, subst_inst2,
      subst_pairT, subst_val, subst_zCodeAbs, subst_le, Fm.subst_eq, gvs_subst_prime,
      gvs_subst_up_shift, gvs_subst_up_shift']
    have ht := zPolyHomTerm_padic_eq f (var 0) (Syn.shift m) (Syn.shift p) (Syn.shift x)
      (Syn.shift zNum) (Syn.shift sDen) hp hz hs1 hscop
    exact (valEq_trans (valEq_symm ht)
      (valEq_symm (valEq_of_eq (zCoeffValBody_eval (zPolyHomTermBody f) (var 0)
        (Syn.shift p) (pairT (Syn.shift x) (pairT (Syn.shift zNum) (pairT (Syn.shift sDen) (Syn.shift m)))))))).andE₁
  · exact zPadicExtVal_zSum_ge (zPolyHomTermBody f) p m (pairT x (pairT zNum (pairT sDen m))) hp2

theorem zPolyHomEval_padic_eq_of_unique (f : PTm 2) {j m : PTm n} (p x zNum sDen : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] le one (zCodeAbs zNum))
    (hs1 : Γ ⊢[PRAAx] le one sDen) (hscop : Γ ⊢[PRAAx] val p sDen ≐ zero)
    (hj : Γ ⊢[PRAAx] lt j m)
    (hstrict : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      valLT (gaussWeight (zCoeffValBody f) (Syn.shift j) (pairT (Syn.shift p) (Syn.shift x))
              (val (Syn.shift p) (zCodeAbs (Syn.shift zNum))) one)
            (gaussWeight (zCoeffValBody f) (var 0) (pairT (Syn.shift p) (Syn.shift x))
              (val (Syn.shift p) (zCodeAbs (Syn.shift zNum))) one))) :
    Γ ⊢[PRAAx] valEq (zPadicExtVal p (zPolyHomEval f m x zNum sDen))
      (gaussVal (zCoeffValBody f) m (pairT p x) (val p (zCodeAbs zNum)) one) := by
  have hstrict' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      valLT (gaussWeight (zCoeffValBody f) (Syn.shift j) (Syn.shift (pairT p x))
              (Syn.shift (val p (zCodeAbs zNum))) (Syn.shift one))
            (gaussWeight (zCoeffValBody f) (var 0) (Syn.shift (pairT p x))
              (Syn.shift (val p (zCodeAbs zNum))) (Syn.shift one))) := by
    simpa only [Syn.shift, subst_pairT, subst_val, subst_zCodeAbs, one, PTm.subst_succ, PTm.subst_zero] using hstrict
  have hun := gaussVal_unique_min_eq (zCoeffValBody f) (pairT p x) (val p (zCodeAbs zNum)) one hj hstrict'
  have hsum : Γ ⊢[PRAAx] valEq (zPadicExtVal p (zPolyHomEval f m x zNum sDen))
      (zPadicExtVal p (inst2 (zPolyHomTermBody f) j (pairT x (pairT zNum (pairT sDen m))))) := by
    refine zPadicExtVal_zSum_unique (zPolyHomTermBody f) p
      (pairT x (pairT zNum (pairT sDen m))) hp hj ?_
    ipra_enter [hi] with [hp, hz, hs1, hscop] using [subst_valLT, subst_zPadicExtVal,
      subst_inst2, subst_pairT, subst_le, Fm.subst_eq, subst_val, subst_zCodeAbs,
      gvs_subst_prime, gvs_subst_up_shift, gvs_subst_up_shift']
    refine .impI ?_
    refine gvs_with_hyp0 fun hne => ?_
    have hst := (hstrict.allOpen.wk.wk.impE hi.wk).impE hne
    exact valLT_congr
      (valEq_symm (zPolyHomTerm_padic_eq f (Syn.shift j) (Syn.shift m) (Syn.shift p) (Syn.shift x)
        (Syn.shift zNum) (Syn.shift sDen) hp.wk hz.wk hs1.wk hscop.wk))
      (valEq_symm (zPolyHomTerm_padic_eq f (var 0) (Syn.shift m) (Syn.shift p) (Syn.shift x)
        (Syn.shift zNum) (Syn.shift sDen) hp.wk hz.wk hs1.wk hscop.wk))
      hst
  have hj_wt := zPolyHomTerm_padic_eq f j m p x zNum sDen hp hz hs1 hscop
  exact valEq_trans hsum (valEq_trans hj_wt (valEq_symm hun.andE₁))

theorem zPolyHomEval_root_slope_break (f : PTm 2) {m : PTm n} (p x zNum sDen : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] le one (zCodeAbs zNum))
    (hs1 : Γ ⊢[PRAAx] le one sDen) (hscop : Γ ⊢[PRAAx] val p sDen ≐ zero)
    (hroot : Γ ⊢[PRAAx] zCodeEq (zPolyHomEval f m x zNum sDen) zCodeZero)
    (hfin : Γ ⊢[PRAAx] valIsFin (gaussVal (zCoeffValBody f) m (pairT p x) (val p (zCodeAbs zNum)) one)) :
    Γ ⊢[PRAAx] le one (gaussSegLen (zCoeffValBody f) m (pairT p x) (val p (zCodeAbs zNum)) one) := by
  refine gauss_root_implies_slope_break (zCoeffValBody f) (zCoeffValBody (zPolyHomTermBody f))
    (pairT p x) (pairT p (pairT x (pairT zNum (pairT sDen m))))
    (zPadicExtVal p (zPolyHomEval f m x zNum sDen))
    (val p (zCodeAbs zNum)) one (zPadicExtVal_isInf hroot) hfin ?_ ?_
  · ipra_enter [hi] with [hp, hz, hs1, hscop] using [subst_valEq, subst_inst2, subst_pairT,
      subst_gaussWeight, subst_val, subst_zCodeAbs, subst_le, Fm.subst_eq,
      gvs_subst_prime, gvs_subst_up_shift, gvs_subst_up_shift']
    exact valEq_trans
      (valEq_of_eq (zCoeffValBody_eval (zPolyHomTermBody f) (var 0)
        (Syn.shift p) (pairT (Syn.shift x) (pairT (Syn.shift zNum) (pairT (Syn.shift sDen) (Syn.shift m))))))
      (zPolyHomTerm_padic_eq f (var 0) (Syn.shift m) (Syn.shift p) (Syn.shift x)
        (Syn.shift zNum) (Syn.shift sDen) hp hz hs1 hscop)
  · ipra_enter [hi] with [hp] using [subst_valLT, subst_valEq, subst_inst2, subst_pairT,
      subst_zPadicExtVal, subst_zPolyHomEval, gvs_subst_prime, gvs_subst_up_shift, gvs_subst_up_shift']
    refine .impI ?_
    refine gvs_with_hyp0 fun hall => ?_
    refine valEq_trans
      (zPadicExtVal_zSum_unique (zPolyHomTermBody f) (Syn.shift p)
        (pairT (Syn.shift x) (pairT (Syn.shift zNum) (pairT (Syn.shift sDen) (Syn.shift m))))
        (Prf.andI hall hp.wk).andE₂ (Prf.andI hall hi.wk).andE₂ ?_)
      (valEq_symm (valEq_of_eq (zCoeffValBody_eval (zPolyHomTermBody f) (var 0)
        (Syn.shift p) (pairT (Syn.shift x) (pairT (Syn.shift zNum) (pairT (Syn.shift sDen) (Syn.shift m)))))))
    simp only [Syn.shift, subst_pairT, gvs_shift_var0]
    refine .allI (.impI (.impI ?_))
    exact valLT_congr
      (valEq_of_eq (zCoeffValBody_eval (zPolyHomTermBody f) (var 1 : PTm (n + 2))
        (Syn.shift (Syn.shift p)) (pairT (Syn.shift (Syn.shift x))
          (pairT (Syn.shift (Syn.shift zNum)) (pairT (Syn.shift (Syn.shift sDen)) (Syn.shift (Syn.shift m)))))))
      (valEq_of_eq (zCoeffValBody_eval (zPolyHomTermBody f) (var 0)
        (Syn.shift (Syn.shift p)) (pairT (Syn.shift (Syn.shift x))
          (pairT (Syn.shift (Syn.shift zNum)) (pairT (Syn.shift (Syn.shift sDen)) (Syn.shift (Syn.shift m)))))))
      ((hall.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0)

/-- Masked coded-integer term `f(i, x) * g(k ∸ i, y)` for Cauchy convolution. -/
def zPolyCauchyTerm (f g : PTm 2) (i k m₁ m₂ x y : PTm n) : PTm n :=
  valIte (cauchyMask i k m₁ m₂) (zCodeMul (inst2 f i x) (inst2 g (monus k i) y)) zCodeZero

/-- Closed `PTm 2` body packaging `(i, ⟨k, ⟨m₁, ⟨m₂, ⟨x, y⟩⟩⟩⟩)`. -/
def zPolyCauchyTermBody (f g : PTm 2) : PTm 2 :=
  zPolyCauchyTerm f g (var 0)
    (fstT (var 1))
    (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1)))))
    (sndT (sndT (sndT (sndT (var 1)))))

/-- Coded-integer Cauchy convolution `∑_{a+b=k, a<m₁, b<m₂} f(a,x) * g(b,y)`. -/
def zPolyCauchyCoeff (f g : PTm 2) (k m₁ m₂ x y : PTm n) : PTm n :=
  zSum (zPolyCauchyTermBody f g) (succ k) (pairT k (pairT m₁ (pairT m₂ (pairT x y))))

/-- Closed `PTm 2` body computing the `k`-th Cauchy product coefficient packed with `⟨m₁, ⟨m₂, ⟨x, y⟩⟩⟩`. -/
def zPolyCauchyCoeffBody (f g : PTm 2) : PTm 2 :=
  zPolyCauchyCoeff f g (var 0)
    (fstT (var 1))
    (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1))))

@[simp] theorem subst_zPolyCauchyTerm {m : ℕ} (σ : Fin n → PTm m)
    (f g : PTm 2) (i k m₁ m₂ x y : PTm n) :
    Syn.subst σ (zPolyCauchyTerm f g i k m₁ m₂ x y) =
      zPolyCauchyTerm f g (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ m₁) (Syn.subst σ m₂)
        (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [zPolyCauchyTerm, subst_valIte, subst_cauchyMask, subst_zCodeMul, subst_inst2,
    PTm.subst_monus, subst_zCodeZero]

@[simp] theorem subst_zPolyCauchyCoeff {m : ℕ} (σ : Fin n → PTm m)
    (f g : PTm 2) (k m₁ m₂ x y : PTm n) :
    Syn.subst σ (zPolyCauchyCoeff f g k m₁ m₂ x y) =
      zPolyCauchyCoeff f g (Syn.subst σ k) (Syn.subst σ m₁) (Syn.subst σ m₂)
        (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [zPolyCauchyCoeff, subst_zSum, PTm.subst_succ, subst_pairT]

theorem zPolyCauchyTermBody_eval (f g : PTm 2) (i k m₁ m₂ x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (zPolyCauchyTermBody f g) i (pairT k (pairT m₁ (pairT m₂ (pairT x y)))) ≐
      zPolyCauchyTerm f g i k m₁ m₂ x y := by
  change Γ ⊢[PRAAx]
    Syn.subst ![i, pairT k (pairT m₁ (pairT m₂ (pairT x y)))] (zPolyCauchyTermBody f g) ≐
      zPolyCauchyTerm f g i k m₁ m₂ x y
  rw [zPolyCauchyTermBody]
  simp only [subst_zPolyCauchyTerm, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    subst_fstT, subst_sndT]
  have hk := fst_pair (Γ := Γ) k (pairT m₁ (pairT m₂ (pairT x y)))
  have hs1 := snd_pair (Γ := Γ) k (pairT m₁ (pairT m₂ (pairT x y)))
  have hm₁ := (congrFst hs1).eqTrans (fst_pair m₁ (pairT m₂ (pairT x y)))
  have hs2 := (congrSnd hs1).eqTrans (snd_pair m₁ (pairT m₂ (pairT x y)))
  have hm₂ := (congrFst hs2).eqTrans (fst_pair m₂ (pairT x y))
  have hs3 := (congrSnd hs2).eqTrans (snd_pair m₂ (pairT x y))
  have hx := (congrFst hs3).eqTrans (fst_pair x y)
  have hy := (congrSnd hs3).eqTrans (snd_pair x y)
  ipra_congr (zPolyCauchyTerm f g (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl i, hk, hm₁, hm₂, hx, hy]

theorem zPolyCauchyCoeffBody_eval (f g : PTm 2) (k m₁ m₂ x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (zPolyCauchyCoeffBody f g) k (pairT m₁ (pairT m₂ (pairT x y))) ≐
      zPolyCauchyCoeff f g k m₁ m₂ x y := by
  change Γ ⊢[PRAAx]
    Syn.subst ![k, pairT m₁ (pairT m₂ (pairT x y))] (zPolyCauchyCoeffBody f g) ≐
      zPolyCauchyCoeff f g k m₁ m₂ x y
  rw [zPolyCauchyCoeffBody]
  simp only [subst_zPolyCauchyCoeff, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    subst_fstT, subst_sndT]
  have hm₁ := fst_pair (Γ := Γ) m₁ (pairT m₂ (pairT x y))
  have hs1 := snd_pair (Γ := Γ) m₁ (pairT m₂ (pairT x y))
  have hm₂ := (congrFst hs1).eqTrans (fst_pair m₂ (pairT x y))
  have hs2 := (congrSnd hs1).eqTrans (snd_pair m₂ (pairT x y))
  have hx := (congrFst hs2).eqTrans (fst_pair x y)
  have hy := (congrSnd hs2).eqTrans (snd_pair x y)
  ipra_congr (zPolyCauchyCoeff f g (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl k, hm₁, hm₂, hx, hy]

private theorem zPolyCauchyTerm_padic_eq (f g : PTm 2) (i k m₁ m₂ p x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] valEq (zPadicExtVal p (zPolyCauchyTerm f g i k m₁ m₂ x y))
      (cauchyTermVal (zCoeffValBody f) (zCoeffValBody g) i k m₁ m₂ (pairT p x) (pairT p y)) := by
  ipra_cases (zero_or_succ (cauchyMask i k m₁ m₂)) as [hm0, hms] with [hp]
  · ipra_obtain ⟨hik, ⟨ham₁, ham₂⟩⟩ := cauchyMask_elim hm0
    have hl := valIte_zero (zCodeMul (inst2 f i x) (inst2 g (monus k i) y)) (zCodeZero : PTm n) hm0
    have hl_v := congrZPadicExtVal (.eqRefl p) hl
    have hr := cauchyTermVal_valid (zCoeffValBody f) (zCoeffValBody g) (pairT p x) (pairT p y) hik ham₁ ham₂
    have hmul := valEq_trans (valEq_of_eq hl_v) (zPadicExtVal_mul (inst2 f i x) (inst2 g (monus k i) y) hp)
    exact valEq_trans hmul (valEq_trans
      (valAdd_congr (valEq_of_eq (zCoeffValBody_eval f i p x).eqSymm)
        (valEq_of_eq (zCoeffValBody_eval g (monus k i) p y).eqSymm))
      (valEq_of_eq hr.eqSymm))
  · have hpos := Order.zero_lt_of_eq_succ hms
    have hl := valIte_pos (zCodeMul (inst2 f i x) (inst2 g (monus k i) y)) (zCodeZero : PTm n) hpos
    have hl_inf := zPadicExtVal_isInf (p := p) (congrAdd (congrFst hl) (congrSnd hl).eqSymm)
    have hr := valIte_pos (valAdd (inst2 (zCoeffValBody f) i (pairT p x))
      (inst2 (zCoeffValBody g) (monus k i) (pairT p y))) (valInf : PTm n) hpos
    exact valEq_trans (valEq_inf_of_isInf hl_inf) (valEq_symm (valEq_inf_of_isInf (gvs_valIsInf_of_eq_inf hr)))

theorem zPolyCauchy_cauchy_ge (f g : PTm 2) (k m₁ m₂ p x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] valLE (cauchyMin (zCoeffValBody f) (zCoeffValBody g) k m₁ m₂ (pairT p x) (pairT p y))
      (zPadicExtVal p (zPolyCauchyCoeff f g k m₁ m₂ x y)) := by
  have hp2 := gvs_prime_ge_two hp
  have hge := zPadicExtVal_zSum_ge (zPolyCauchyTermBody f g) p (succ k)
    (pairT k (pairT m₁ (pairT m₂ (pairT x y)))) hp2
  have hcongr : Γ ⊢[PRAAx] valEq
      (cauchyMin (zCoeffValBody f) (zCoeffValBody g) k m₁ m₂ (pairT p x) (pairT p y))
      (valMinOver (zCoeffValBody (zPolyCauchyTermBody f g)) (succ k)
        (pairT p (pairT k (pairT m₁ (pairT m₂ (pairT x y)))))) := by
    refine valMinOver_congr ?_
    ipra_enter [hi] with [hp] using [subst_valEq, subst_inst2, subst_pairT,
      gvs_subst_prime, gvs_subst_up_shift, gvs_subst_up_shift']
    exact valEq_trans
      (valEq_of_eq (cauchyTermValBody_eval (zCoeffValBody f) (zCoeffValBody g) (var 0)
        (Syn.shift k) (Syn.shift m₁) (Syn.shift m₂) (pairT (Syn.shift p) (Syn.shift x)) (pairT (Syn.shift p) (Syn.shift y))))
      (valEq_trans
        (valEq_symm (zPolyCauchyTerm_padic_eq f g (var 0) (Syn.shift k) (Syn.shift m₁) (Syn.shift m₂)
          (Syn.shift p) (Syn.shift x) (Syn.shift y) hp))
        (valEq_of_eq ((zCoeffValBody_eval (zPolyCauchyTermBody f g) (var 0) (Syn.shift p)
          (pairT (Syn.shift k) (pairT (Syn.shift m₁) (pairT (Syn.shift m₂) (pairT (Syn.shift x) (Syn.shift y)))))).eqTrans
          (congrZPadicExtVal (.eqRefl (Syn.shift p))
            (zPolyCauchyTermBody_eval f g (var 0) (Syn.shift k) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y)))).eqSymm))
  exact valLE_congr (valEq_symm hcongr) (valEq_refl _) hge

private theorem zPolyCauchy_cauchy_hypotheses (f g : PTm 2) {m m₁ m₂ : PTm n}
    (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] (Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (cauchyMin (zCoeffValBody f) (zCoeffValBody g) (var 0) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift (pairT p x)) (Syn.shift (pairT p y)))
        (inst2 (zCoeffValBody (zPolyCauchyCoeffBody f g)) (var 0) (Syn.shift (pairT p (pairT m₁ (pairT m₂ (pairT x y)))))))) ⋏
      (Fm.all (lt (var 0) (Syn.shift m) ⟶
        Fm.all (lt (var 0) (succ (var 1)) ⟶
          lt (var 0) (Syn.shift (Syn.shift m₁)) ⟶
          lt (monus (var 1) (var 0)) (Syn.shift (Syn.shift m₂)) ⟶
          (Fm.all (lt (var 0) (succ (var 2)) ⟶ neg (var 0 ≐ var 1) ⟶
            valLT (cauchyTermVal (zCoeffValBody f) (zCoeffValBody g) (var 1) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift (pairT p x)))) (Syn.shift (Syn.shift (Syn.shift (pairT p y)))))
                  (cauchyTermVal (zCoeffValBody f) (zCoeffValBody g) (var 0) (var 2) (Syn.shift (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift (Syn.shift m₂))) (Syn.shift (Syn.shift (Syn.shift (pairT p x)))) (Syn.shift (Syn.shift (Syn.shift (pairT p y))))))) ⟶
          valEq (inst2 (zCoeffValBody (zPolyCauchyCoeffBody f g)) (var 1) (Syn.shift (Syn.shift (pairT p (pairT m₁ (pairT m₂ (pairT x y)))))))
            (valAdd (inst2 (zCoeffValBody f) (var 0) (Syn.shift (Syn.shift (pairT p x))))
              (inst2 (zCoeffValBody g) (monus (var 1) (var 0)) (Syn.shift (Syn.shift (pairT p y)))))))) := by
  refine .andI ?_ ?_
  · ipra_enter [hi] with [hp] using [subst_valLE, subst_cauchyMin, subst_inst2, subst_pairT,
      gvs_subst_prime, gvs_subst_up_shift, gvs_subst_up_shift']
    have hge := zPolyCauchy_cauchy_ge f g (var 0) (Syn.shift m₁) (Syn.shift m₂)
      (Syn.shift p) (Syn.shift x) (Syn.shift y) hp
    exact valLE_congr (valEq_refl _)
      (valEq_of_eq ((zCoeffValBody_eval (zPolyCauchyCoeffBody f g) (var 0) (Syn.shift p)
        (pairT (Syn.shift m₁) (pairT (Syn.shift m₂) (pairT (Syn.shift x) (Syn.shift y))))).eqTrans
        (congrZPadicExtVal (.eqRefl (Syn.shift p))
          (zPolyCauchyCoeffBody_eval f g (var 0) (Syn.shift m₁) (Syn.shift m₂) (Syn.shift x) (Syn.shift y)))).eqSymm)
      hge
  · ipra_enter [hk] with [hp] using [subst_valLT, subst_valEq, subst_valAdd, subst_cauchyTermVal,
      subst_inst2, subst_pairT, PTm.subst_succ, PTm.subst_monus, gvs_subst_neg,
      gvs_subst_prime, gvs_subst_up_shift, gvs_subst_up_shift']
    ipra_enter [hj] with [hp] using [subst_valLT, subst_valEq, subst_valAdd, subst_cauchyTermVal,
      subst_inst2, subst_pairT, PTm.subst_succ, PTm.subst_monus, gvs_subst_neg,
      gvs_subst_prime, gvs_subst_up_shift, gvs_subst_up_shift']
    refine .impI ?_; refine gvs_with_hyp0 fun hj_m1 => ?_
    refine .impI ?_; refine gvs_with_hyp0 fun hkj_m2 => ?_
    refine .impI ?_; refine gvs_with_hyp0 fun huniq_in => ?_
    let p2 := Syn.shift (Syn.shift p)
    let x2 := Syn.shift (Syn.shift x)
    let y2 := Syn.shift (Syn.shift y)
    let m1_2 := Syn.shift (Syn.shift m₁)
    let m2_2 := Syn.shift (Syn.shift m₂)
    let k1 : PTm (n + 2) := var 1
    have hp2 := (Prf.andI huniq_in hp.wk.wk.wk).andE₂
    have hj_w := (Prf.andI huniq_in hj.wk.wk.wk).andE₂
    have hsum := zPadicExtVal_zSum_unique (zPolyCauchyTermBody f g) p2
      (pairT k1 (pairT m1_2 (pairT m2_2 (pairT x2 y2)))) hp2 hj_w ?_
    · exact valEq_trans
        (valEq_of_eq ((zCoeffValBody_eval (zPolyCauchyCoeffBody f g) k1 p2
            (pairT m1_2 (pairT m2_2 (pairT x2 y2)))).eqTrans
          (congrZPadicExtVal (.eqRefl p2)
            (zPolyCauchyCoeffBody_eval f g k1 m1_2 m2_2 x2 y2))))
        (valEq_trans hsum
          (valEq_trans
            (valEq_of_eq (congrZPadicExtVal (.eqRefl p2)
              (zPolyCauchyTermBody_eval f g (var 0) k1 m1_2 m2_2 x2 y2)))
            (valEq_trans (zPolyCauchyTerm_padic_eq f g (var 0) k1 m1_2 m2_2 p2 x2 y2 hp2)
              (valEq_of_eq (cauchyTermVal_valid (zCoeffValBody f) (zCoeffValBody g)
                (pairT p2 x2) (pairT p2 y2) (Order.le_of_lt_succ hj_w) hj_m1.wk.wk hkj_m2.wk)))))
    · dsimp only [k1, p2, m1_2, m2_2, x2, y2]
      simp only [Syn.shift, PTm.subst_succ, subst_pairT, gvs_shift_var0, gvs_shift_var1]
      refine .allI (.impI (.impI ?_))
      exact valLT_congr
        (valEq_symm (valEq_trans
          (valEq_of_eq (congrZPadicExtVal (.eqRefl (Syn.shift p2))
            (zPolyCauchyTermBody_eval f g (var 1 : PTm (n + 3)) (var 2 : PTm (n + 3))
              (Syn.shift m1_2) (Syn.shift m2_2) (Syn.shift x2) (Syn.shift y2))))
          (zPolyCauchyTerm_padic_eq f g (var 1 : PTm (n + 3)) (var 2 : PTm (n + 3))
            (Syn.shift m1_2) (Syn.shift m2_2) (Syn.shift p2) (Syn.shift x2) (Syn.shift y2)
            (gvs_prime_shift hp2).wk.wk)))
        (valEq_symm (valEq_trans
          (valEq_of_eq (congrZPadicExtVal (.eqRefl (Syn.shift p2))
            (zPolyCauchyTermBody_eval f g (var 0) (var 2 : PTm (n + 3))
              (Syn.shift m1_2) (Syn.shift m2_2) (Syn.shift x2) (Syn.shift y2))))
          (zPolyCauchyTerm_padic_eq f g (var 0) (var 2 : PTm (n + 3))
            (Syn.shift m1_2) (Syn.shift m2_2) (Syn.shift p2) (Syn.shift x2) (Syn.shift y2)
            (gvs_prime_shift hp2).wk.wk)))
        ((huniq_in.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0)

theorem zPolyCauchy_gaussVal_eq (f g : PTm 2) {m m₁ m₂ : PTm n}
    (p x y sNum sDen : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal (zCoeffValBody f) m₁ (pairT p x) sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal (zCoeffValBody g) m₂ (pairT p y) sNum sDen))
    (hm_ge : Γ ⊢[PRAAx] le (pred (m₁ + m₂)) m) :
    Γ ⊢[PRAAx] valEq
      (gaussVal (zCoeffValBody (zPolyCauchyCoeffBody f g)) m (pairT p (pairT m₁ (pairT m₂ (pairT x y)))) sNum sDen)
      (valAdd (gaussVal (zCoeffValBody f) m₁ (pairT p x) sNum sDen)
              (gaussVal (zCoeffValBody g) m₂ (pairT p y) sNum sDen)) := by
  have hyps := zPolyCauchy_cauchy_hypotheses f g p x y hp (m := m) (m₁ := m₁) (m₂ := m₂)
  exact gaussVal_cauchy_eq (zCoeffValBody f) (zCoeffValBody g) (zCoeffValBody (zPolyCauchyCoeffBody f g))
    (pairT p x) (pairT p y) (pairT p (pairT m₁ (pairT m₂ (pairT x y)))) sNum sDen hd hfin_f hfin_g hm_ge
    hyps.andE₁ hyps.andE₂

theorem zPolyCauchy_gaussMinIdx_add (f g : PTm 2) {m m₁ m₂ : PTm n}
    (p x y sNum sDen : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal (zCoeffValBody f) m₁ (pairT p x) sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal (zCoeffValBody g) m₂ (pairT p y) sNum sDen))
    (hm_ge : Γ ⊢[PRAAx] le (pred (m₁ + m₂)) m) :
    Γ ⊢[PRAAx]
      gaussMinIdx (zCoeffValBody (zPolyCauchyCoeffBody f g)) m (pairT p (pairT m₁ (pairT m₂ (pairT x y)))) sNum sDen ≐
      gaussMinIdx (zCoeffValBody f) m₁ (pairT p x) sNum sDen + gaussMinIdx (zCoeffValBody g) m₂ (pairT p y) sNum sDen := by
  have hyps := zPolyCauchy_cauchy_hypotheses f g p x y hp (m := m) (m₁ := m₁) (m₂ := m₂)
  exact gaussMinIdx_cauchy_add (zCoeffValBody f) (zCoeffValBody g) (zCoeffValBody (zPolyCauchyCoeffBody f g))
    (pairT p x) (pairT p y) (pairT p (pairT m₁ (pairT m₂ (pairT x y)))) sNum sDen hd hfin_f hfin_g hm_ge
    hyps.andE₁ hyps.andE₂

theorem zPolyCauchy_gaussMaxIdx_add (f g : PTm 2) {m m₁ m₂ : PTm n}
    (p x y sNum sDen : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal (zCoeffValBody f) m₁ (pairT p x) sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal (zCoeffValBody g) m₂ (pairT p y) sNum sDen))
    (hm_ge : Γ ⊢[PRAAx] le (pred (m₁ + m₂)) m) :
    Γ ⊢[PRAAx]
      gaussMaxIdx (zCoeffValBody (zPolyCauchyCoeffBody f g)) m (pairT p (pairT m₁ (pairT m₂ (pairT x y)))) sNum sDen ≐
      gaussMaxIdx (zCoeffValBody f) m₁ (pairT p x) sNum sDen + gaussMaxIdx (zCoeffValBody g) m₂ (pairT p y) sNum sDen := by
  have hyps := zPolyCauchy_cauchy_hypotheses f g p x y hp (m := m) (m₁ := m₁) (m₂ := m₂)
  exact gaussMaxIdx_cauchy_add (zCoeffValBody f) (zCoeffValBody g) (zCoeffValBody (zPolyCauchyCoeffBody f g))
    (pairT p x) (pairT p y) (pairT p (pairT m₁ (pairT m₂ (pairT x y)))) sNum sDen hd hfin_f hfin_g hm_ge
    hyps.andE₁ hyps.andE₂

theorem zPolyCauchy_gaussSegLen_add (f g : PTm 2) {m m₁ m₂ : PTm n}
    (p x y sNum sDen : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one sDen)
    (hfin_f : Γ ⊢[PRAAx] valIsFin (gaussVal (zCoeffValBody f) m₁ (pairT p x) sNum sDen))
    (hfin_g : Γ ⊢[PRAAx] valIsFin (gaussVal (zCoeffValBody g) m₂ (pairT p y) sNum sDen))
    (hm_ge : Γ ⊢[PRAAx] le (pred (m₁ + m₂)) m) :
    Γ ⊢[PRAAx]
      gaussSegLen (zCoeffValBody (zPolyCauchyCoeffBody f g)) m (pairT p (pairT m₁ (pairT m₂ (pairT x y)))) sNum sDen ≐
      gaussSegLen (zCoeffValBody f) m₁ (pairT p x) sNum sDen + gaussSegLen (zCoeffValBody g) m₂ (pairT p y) sNum sDen := by
  have hyps := zPolyCauchy_cauchy_hypotheses f g p x y hp (m := m) (m₁ := m₁) (m₂ := m₂)
  exact gaussSegLen_cauchy_add (zCoeffValBody f) (zCoeffValBody g) (zCoeffValBody (zPolyCauchyCoeffBody f g))
    (pairT p x) (pairT p y) (pairT p (pairT m₁ (pairT m₂ (pairT x y)))) sNum sDen hd hfin_f hfin_g hm_ge
    hyps.andE₁ hyps.andE₂

end LeanProofs.IPRA.Analysis.Polynomials.Valuations
