import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.WeightedReciprocalWindowCriteria
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm

/-!
# Exact Doubling Divisibility Sandwich for the Unweighted Excess Tail

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` and
`Riemann/` (zero `GRH/` and zero `Riemann/` imports).

For the unweighted reciprocal-window excess tail
`E_tail(A, B) := projectedProduct 1 excessOnlyProfile A B 0`,
we prove an exact, zero-`O(A B)`-loss doubling comparison between
`E_tail(A, B)` and `E_tail(2A, 2B)` valid for all `1 ≤ A ≤ B`:

1. `E_tail(A, B)^4 · (lcmu A)^{2B} · excessBand A B ∣ E_tail(2A, 2B)`
2. `E_tail(2A, 2B) ∣ E_tail(A, B)^4 · (lcmu A)^{2B + 3} · excessBand A B`

where `excessBand A B` captures only the prime powers `A < q^{i+1} ≤ 2A`:
`v_q(excessBand A B) = ∑_{i < 2A, A < q^{i+1}} (⌊4AB / q^{i+1}⌋ ∸ 2B)`.

For `q^{i+1} ≤ A`, `4 ⌊AB/q^{i+1}⌋ ≤ ⌊4AB/q^{i+1}⌋ ≤ 4 ⌊AB/q^{i+1}⌋ + 3`
gives `4 (⌊AB/q^{i+1}⌋ ∸ B) + 2B ≤ ⌊4AB/q^{i+1}⌋ ∸ 2B ≤ 4 (⌊AB/q^{i+1}⌋ ∸ B) + (2B + 3)`
with zero monus underflow; the `+ 2B` shift sums to `2B · v_q(lcmu A)`
independent of remainders, and the remaining discrepancy is only `lcmu(A)^3`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation
  (val isP isP_of_prime prime_of_isP subst_val pw_pos' lt_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm
  (PE XE val_PE inst2_XE dvd_of_all_val_le)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto
  (lcmu lcmu_pos pw_val_le_of_pos le_val_of_pow_le val_le_of_lt_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLcm (excess excess_at)
open LeanProofs.IPRA.Combinatorics.LegendreFact (ltB inst2_ltB count_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_of_pos' {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] le one a :=
  le_congr (.eqRefl one) h.eqSymm (Common.one_le_succ (pred a))

private theorem pos_mul' {a b : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] a * b ≐ succ (pred (a * b)) :=
  Combinatorics.Binomial.pos_mul ha hb

private theorem inst2_one_eq (i z : PTm n) :
    inst2 (one : PTm 2) i z = (one : PTm n) := by
  simp [inst2, one]

private theorem val_pw_eq {q a : PTm n} (hq : Γ ⊢[PRAAx] prime q)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (k : PTm n) :
    Γ ⊢[PRAAx] val q (pw a k) ≐ k * val q a := by
  ipra_induct k using [subst_val, pw]
  · exact ((Mobius.congrVal (.eqRefl q) (pw_zero a)).eqTrans
      (ValuationMul.val_one (Mobius.prime_two hq))).eqTrans (zero_mul _).eqSymm
  · ipra_step [ih] using [subst_val, pw]
    have hq' := (Fermat.prime_shift hq).wk (ψ := val (Syn.shift q) (pw (Syn.shift a) (var 0)) ≐
        var 0 * val (Syn.shift q) (Syn.shift a))
    have ha' := MobiusBounds.shift_pos ha
    have hp : _ ⊢[PRAAx] pw (Syn.shift a) (var 0) ≐
        succ (pred (pw (Syn.shift a) (var 0))) :=
      pw_pos' ha' (var 0)
    have hstep := ValuationMul.val_mul hq' hp.wk ha'.wk
    let Δ' : List (Fm PTm (n + 1)) :=
      (val (Syn.shift q) (pw (Syn.shift a) (var 0)) ≐ var 0 * val (Syn.shift q) (Syn.shift a)) ::
        List.map Fm.shift Γ
    have hmul : Δ' ⊢[PRAAx] val (Syn.shift q) (pw (Syn.shift a) (succ (var 0))) ≐
        val (Syn.shift q) (pw (Syn.shift a) (var 0) * Syn.shift a) :=
      Mobius.congrVal (.eqRefl (Syn.shift q)) (pw_succ (Syn.shift a) (var 0))
    exact hmul.eqTrans (hstep.eqTrans ((congrAdd ih (.eqRefl _)).eqTrans (succ_mul _ _).eqSymm))

-- ============================================================================
-- Section 1: Exact prime valuations of unweighted projected products
-- ============================================================================

/-- Unweighted excess tail `∏_{p ≤ B} p^{excess p (A·B) B A}`. -/
abbrev unweightedExcessTail (A B : PTm n) : PTm n :=
  projectedProduct (one : PTm 2) excessOnlyProfile A B zero

/-- Unweighted `projectedProduct 1 e X Y 0` equals `BinomialLcm.PE e` up to `Y + 1`. -/
theorem projectedProduct_one_eq_PE (e : PTm 2) (X Y : PTm n) :
    Γ ⊢[PRAAx] projectedProduct (one : PTm 2) e X Y zero ≐
      ap2 (prodF (PE e)) (succ Y) (pairT X Y) := by
  let t := pairT X Y
  have hzero : Γ ⊢[PRAAx] inst2 (PE e) zero t ≐ one := by
    have hpe : Γ ⊢[PRAAx] inst2 (PE e) zero t ≐ pw zero (isP zero * inst2 e zero t) := by
      ipra_eval [PE, pw, subst_isP, subst_inst2]
    exact hpe.eqTrans
      ((congrAp2 powF (mul_eq_zero_of_left Mobius.isP_zero) (.eqRefl zero)).eqTrans (pw_zero zero))
  have hstart : Γ ⊢[PRAAx] ap2 (prodF (PE e)) (succ Y) t ≐
      ap2 (prodF (offB (PE e))) Y (pairT one t) := by
    have hsplit : Γ ⊢[PRAAx] ap2 (prodF (PE e)) (succ Y) t ≐
        ap2 (prodF (PE e)) one t * ap2 (prodF (offB (PE e))) Y (pairT one t) :=
      prod_split_of_eq (PE e) (x := t) ((succ_eq_add_one Y).eqTrans (add_comm Y one))
    have h1 := (prod_succ' (PE e) zero t).eqTrans
      ((congrMul (prod_zero _ t) hzero).eqTrans (one_mul one))
    exact hsplit.eqTrans ((congrMul h1 (.eqRefl _)).eqTrans (one_mul _))
  refine Prf.eqTrans ?_ hstart.eqSymm
  unfold projectedProduct
  dsimp only [t]
  ipra_prod_congr [_hi] using [subst_pairT, one]
  ipra_scope i _ Δ shifting [X, Y]
  let t' := pairT X' Y'
  have hidx : Δ ⊢[PRAAx] one + i ≐ succ i :=
    (add_comm one i).eqTrans (succ_eq_add_one i).eqSymm
  have hl := projected_row_at (Γ := Δ) (one : PTm 2) e i zero t'
  rw [inst2_one_eq] at hl
  have hpe : Δ ⊢[PRAAx] inst2 (PE e) (succ i) t' ≐
      pw (succ i) (isP (succ i) * inst2 e (succ i) t') := by
    ipra_eval [PE, pw, subst_isP, subst_inst2]
  have hr := (inst2_offB_pair (PE e) i one t').eqTrans
    ((congrInst2 (PE e) hidx (.eqRefl t')).eqTrans hpe)
  exact hl.eqTrans
    ((congrAp2 powF (congrMul (.eqRefl _) (one_mul _)) (.eqRefl (succ i))).eqTrans hr.eqSymm)

/-- Every unweighted projected product is positive. -/
theorem projectedProduct_one_pos (e : PTm 2) (X Y : PTm n) :
    Γ ⊢[PRAAx] projectedProduct (one : PTm 2) e X Y zero ≐
      succ (pred (projectedProduct (one : PTm 2) e X Y zero)) :=
  Common.pos_of_one_le (projected_positive (one : PTm 2) e X Y zero)

/-- Exact prime valuation of any unweighted projected product for any prime `q`. -/
theorem val_projectedProduct_one (e : PTm 2) (X Y q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] val q (projectedProduct (one : PTm 2) e X Y zero) ≐
      inst2 e q (pairT X Y) * sg (monus (succ Y) q) := by
  refine (Mobius.congrVal (.eqRefl q) (projectedProduct_one_eq_PE e X Y)).eqTrans ?_
  refine (val_PE hq e (succ Y) (pairT X Y)).eqTrans ?_
  have hxe : Γ ⊢[PRAAx] inst2 (XE e) q (pairT X Y) ≐ inst2 e q (pairT X Y) := by
    rw [inst2_XE]
    exact (congrMul (isP_of_prime hq) (.eqRefl _)).eqTrans (one_mul _)
  exact congrMul hxe (.eqRefl _)

/-- For a prime `q ≤ Y`, the valuation of `projectedProduct 1 e X Y 0` is `e(q, (X, Y))`. -/
theorem val_projectedProduct_one_le (e : PTm 2) (X Y q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hqY : Γ ⊢[PRAAx] le q Y) :
    Γ ⊢[PRAAx] val q (projectedProduct (one : PTm 2) e X Y zero) ≐ inst2 e q (pairT X Y) := by
  have hsg : Γ ⊢[PRAAx] sg (monus (succ Y) q) ≐ one :=
    Totatives.sg_lt (Order.lt_succ_of_le hqY)
  exact (val_projectedProduct_one e X Y q hq).eqTrans
    ((congrMul (.eqRefl _) hsg).eqTrans (Common.mul_one_right _))

/-- For a prime `q > Y`, the valuation of `projectedProduct 1 e X Y 0` is `0`. -/
theorem val_projectedProduct_one_gt (e : PTm 2) (X Y q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hYq : Γ ⊢[PRAAx] lt Y q) :
    Γ ⊢[PRAAx] val q (projectedProduct (one : PTm 2) e X Y zero) ≐ zero := by
  have hsg : Γ ⊢[PRAAx] sg (monus (succ Y) q) ≐ zero := Totatives.sg_le hYq
  exact (val_projectedProduct_one e X Y q hq).eqTrans
    ((congrMul (.eqRefl _) hsg).eqTrans (mul_zero _))

-- ============================================================================
-- Section 2: Excess vanishing, range extension, and 4x quotient bounds
-- ============================================================================

/-- For any prime `q ≥ A`, every excess term `⌊AB / q^{i+1}⌋ ∸ B` vanishes. -/
theorem excess_zero_of_le_prime (A B q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hAq : Γ ⊢[PRAAx] le A q) :
    Γ ⊢[PRAAx] excess q (A * B) B A ≐ zero := by
  refine sum_zero_of_bounded FactorialLcm.excessBody (pairT (pairT q (A * B)) B) A ?_
  ipra_enter [_hi] with [hq, hAq] using [subst_pairT]
  ipra_scope i _ Δ shifting [A, B, q]
  have hq1 : Δ ⊢[PRAAx] le one q' := le_trans Common.one_le_two hq.andE₁
  have hpow_ge_q : Δ ⊢[PRAAx] le q' (pw q' (succ i)) :=
    le_congr (pw_one q') (.eqRefl _) (pw_le_pw_exp hq1 (Common.one_le_succ i))
  have hpow_ge_A : Δ ⊢[PRAAx] le A' (pw q' (succ i)) := le_trans hAq hpow_ge_q
  have hpos := Common.pos_of_one_le (le_trans hq1 hpow_ge_q)
  have hq_le_B : Δ ⊢[PRAAx] le (quo (A' * B') (pw q' (succ i))) B' := by
    have h1 := Division.mul_quo_le (x := A' * B') hpos
    have h2 := le_trans (mul_le_mul_right _ hpow_ge_A) h1
    ipra_cases (zero_or_succ A') as [hz, hsp] with [h2]
    · have h0 : _ ⊢[PRAAx] A' * B' ≐ zero := mul_eq_zero_of_left hz
      have hq0 : _ ⊢[PRAAx] quo (A' * B') (pw q' (succ i)) ≐ zero :=
        (congrAp2 quoF h0 (.eqRefl _)).eqTrans (by
          exact le_antisymm (Order.le_of_lt_succ
            (Division.quo_lt_of_lt_mul hpos.wk (by
              exact le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm
                (le_trans (le_refl one) (le_trans hq1.wk hpow_ge_q.wk))))) (zero_le _))
      exact le_congr hq0.eqSymm (.eqRefl _) (zero_le _)
    · have hA1 : _ ⊢[PRAAx] le one A' := le_congr (.eqRefl one) hsp.eqSymm (Common.one_le_succ _)
      exact Common.mul_cancel_le hA1 h2
  exact (excess_at (Γ := Δ) q' (A' * B') B' i).eqTrans hq_le_B

/-- For any prime `q`, `val q (unweightedExcessTail A B) = excess q (A * B) B A`
whenever `A ≤ B` (both for `q ≤ B` and for `q > B`). -/
theorem val_unweightedExcessTail_eq (A B q : PTm n)
    (hab : Γ ⊢[PRAAx] le A B) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] val q (unweightedExcessTail A B) ≐ excess q (A * B) B A := by
  ipra_cases (lt_or_le B q) as [hbig, hsmall] with [hab, hq]
  · exact (val_projectedProduct_one_gt excessOnlyProfile A B q hq hbig).eqTrans
      (excess_zero_of_le_prime A B q hq (le_trans hab (le_of_lt hbig))).eqSymm
  · exact (val_projectedProduct_one_le excessOnlyProfile A B q hq hsmall).eqTrans
      (excess_only_profile_at A B q)

/-- Extending the excess sum upper limit from `A` to `2 * A` adds only zeros. -/
theorem excess_extend_two (A B q : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] excess q (A * B) B (two * A) ≐ excess q (A * B) B A :=
  FactorialLcm.excess_cut q (A * B) B A (two * A) hq.andE₁ (le_refl (A * B)) (by ipra_le 𝔞 A)

/-- Exact `4×` quotient bounds: for `1 ≤ b`,
`4 · ⌊D/b⌋ ≤ ⌊4D/b⌋ ≤ 4 · ⌊D/b⌋ + 3`. -/
theorem quo_four_bounds (D b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (num 4 * quo D b) (quo (num 4 * D) b) ⋏
      le (quo (num 4 * D) b) (num 4 * quo D b + num 3) := by
  have hb_pos := Common.pos_of_one_le hb
  have hlo : Γ ⊢[PRAAx] le (num 4 * quo D b) (quo (num 4 * D) b) :=
    Division.le_quo_of_mul_le hb_pos
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) (Division.mul_quo_le hb_pos)))
  have hdm := div_mod_eq (Γ := Γ) D b
  have hr : Γ ⊢[PRAAx] lt (rem D b) b := (div_mod_at (Γ := Γ) (x := D) hb_pos).andE₂
  have h4r : Γ ⊢[PRAAx] lt (num 4 * rem D b) (b * num 4) := by
    have hmul : Γ ⊢[PRAAx] le (num 4 * succ (rem D b)) (num 4 * b) := mul_le_mul_left (num 4) hr
    have hsucc_le : Γ ⊢[PRAAx] le (succ (num 4 * rem D b)) (num 4 * succ (rem D b)) := by
      ipra_le 3
    exact le_trans hsucc_le (le_congr (.eqRefl _) (by ipra_ring) hmul)
  have h4D : Γ ⊢[PRAAx] lt (num 4 * D) (b * succ (num 4 * quo D b + num 3)) := by
    have hexp : Γ ⊢[PRAAx] num 4 * D ≐ b * (num 4 * quo D b) + num 4 * rem D b :=
      (congrMul (.eqRefl (num 4)) hdm).eqTrans (by ipra_ring)
    have hrhs : Γ ⊢[PRAAx] b * (num 4 * quo D b) + b * num 4 ≐
        b * succ (num 4 * quo D b + num 3) := by
      have hs := succ_eq_add_one (Γ := Γ) (num 4 * quo D b + num 3)
      exact (congrMul (.eqRefl b) hs).eqTrans (by ipra_ring) |>.eqSymm
    have hadd : Γ ⊢[PRAAx] lt (b * (num 4 * quo D b) + num 4 * rem D b)
        (b * (num 4 * quo D b) + b * num 4) :=
      le_congr (add_succ _ _) (.eqRefl _)
        (add_le_add_left (b * (num 4 * quo D b)) h4r)
    exact lt_congr hexp.eqSymm hrhs hadd
  have hhi : Γ ⊢[PRAAx] le (quo (num 4 * D) b) (num 4 * quo D b + num 3) :=
    Order.le_of_lt_succ (Division.quo_lt_of_lt_mul hb_pos h4D)
  exact .andI hlo hhi

/-- For a prime `q`, `∑_{i < 2A} sg(⌊A / q^{i+1}⌋) = v_q(lcmu A)`. -/
theorem sum_sg_quo_two_eq_val_lcmu (q A : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] ap2 (sumF (sg (quo (fstT (sndT (var 1))) (pw (fstT (var 1)) (succ (var 0))))))
        (two * A) (pairT q (pairT A A)) ≐ val q (lcmu A) := by
  let sgBody : PTm 2 := sg (quo (fstT (sndT (var 1))) (pw (fstT (var 1)) (succ (var 0))))
  have hbound : Γ ⊢[PRAAx] le (val q (lcmu A)) (two * A) :=
    le_trans (val_le_of_lt_pow hq (lt_of_le_of_lt (le_succ_self A) (lt_pw hq.andE₁ (succ A))))
      (by ipra_le 𝔞 A)
  have hcongr : Γ ⊢[PRAAx] ap2 (sumF sgBody) (two * A) (pairT q (pairT A A)) ≐
      ap2 (sumF ltB) (two * A) (val q (lcmu A)) := by
    refine sum_congr_bounded sgBody ltB (pairT q (pairT A A)) (val q (lcmu A)) (two * A) ?_
    ipra_enter [_hi] with [hq] using [subst_pairT]
    ipra_scope i _ Δ shifting [q, A]
    have hs : Δ ⊢[PRAAx] inst2 sgBody i (pairT q' (pairT A' A')) ≐
        sg (quo A' (pw q' (succ i))) := by
      ipra_eval! [sgBody, pw, quo]
    refine hs.eqTrans ?_
    have hb1 : Δ ⊢[PRAAx] le one (pw q' (succ i)) :=
      pw_one_le (le_trans Common.one_le_two hq.andE₁) _
    have hb_pos := Common.pos_of_one_le hb1
    rw [inst2_ltB]
    ipra_cases (lt_or_le i (val q' (lcmu A'))) as [inside, outside] with [hq, hb1, hb_pos]
    · have hsmall : _ ⊢[PRAAx] le (pw q' (succ i)) A' :=
        le_trans (pw_le_pw_exp (le_trans Common.one_le_two hq.andE₁) inside)
          (pw_val_le_of_pos hq (Common.pos_of_one_le (le_trans (Common.one_le_succ i) inside)))
      have hq1 : _ ⊢[PRAAx] le one (quo A' (pw q' (succ i))) :=
        Division.le_quo_of_mul_le hb_pos
          (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) hsmall)
      exact ((Probability.MedianCounts.congrSg (monus_zero _).eqSymm).eqTrans
        (Totatives.sg_lt hq1)).eqTrans (Totatives.sg_lt inside).eqSymm
    · have hzero : le (val q' (lcmu A')) i :: Δ ⊢[PRAAx] quo A' (pw q' (succ i)) ≐ zero := by
        ipra_cases (zero_or_succ (quo A' (pw q' (succ i)))) as [hz, hs'] with [hq, hb_pos, outside]
        · exact hz
        · have hbig : _ ⊢[PRAAx] le (pw q' (succ i)) A' :=
            le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
              (mul_le_mul_left _ (le_congr (.eqRefl one) hs'.eqSymm (Common.one_le_succ _))))
              (Division.mul_quo_le hb_pos)
          exact not_succ_le_self i _ (le_trans (le_val_of_pow_le hq hbig) outside)
      exact (Probability.MedianCounts.congrSg hzero).eqTrans
        (Algebra.CubeRootTwo.sg_zero.eqTrans (Totatives.sg_le outside).eqSymm)
  exact hcongr.eqTrans (count_lt hbound)

-- ============================================================================
-- Section 3: Middle-band decomposition and exact doubling valuation sandwich
-- ============================================================================

/-- Exponent summand for the `A < q^{i+1} ≤ 2A` band of `E_tail(2A, 2B)`. -/
def excessBandTermBody : PTm 2 :=
  let q : PTm 2 := fstT (var 1)
  let A : PTm 2 := fstT (sndT (var 1))
  let B : PTm 2 := sndT (sndT (var 1))
  let b : PTm 2 := pw q (succ (var 0))
  monus (quo ((two * A) * (two * B)) b) (two * B) * sg (monus b A)

/-- Exponent summand for the `q^{i+1} ≤ A` part of `E_tail(2A, 2B)`. -/
def excessLow2TermBody : PTm 2 :=
  let q : PTm 2 := fstT (var 1)
  let A : PTm 2 := fstT (sndT (var 1))
  let B : PTm 2 := sndT (sndT (var 1))
  let b : PTm 2 := pw q (succ (var 0))
  monus (quo ((two * A) * (two * B)) b) (two * B) * sg (quo A b)

/-- Indicator summand `sg(⌊A / q^{i+1}⌋)`. -/
def sgQuoLowBody : PTm 2 :=
  sg (quo (fstT (sndT (var 1))) (pw (fstT (var 1)) (succ (var 0))))

/-- Profile of the middle band `A < q^{i+1} ≤ 2A` at prime `q`, parameter `(A, B)`. -/
def excessBandProfile : PTm 2 :=
  let q : PTm 2 := var 0
  let A : PTm 2 := fstT (var 1)
  let B : PTm 2 := sndT (var 1)
  ap2 (sumF excessBandTermBody) (two * A) (pairT q (pairT A B))

/-- Unweighted middle-band product `∏_{p ≤ 2B} p^{excessBandProfile p (A, B)}`. -/
abbrev unweightedExcessBand (A B : PTm n) : PTm n :=
  ap2 (prodF (PE excessBandProfile)) (succ (two * B)) (pairT A B)

theorem excessBandTermBody_at (q A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 excessBandTermBody i (pairT q (pairT A B)) ≐
      monus (quo ((two * A) * (two * B)) (pw q (succ i))) (two * B) *
        sg (monus (pw q (succ i)) A) := by
  ipra_eval! [excessBandTermBody, pw, quo]

theorem excessLow2TermBody_at (q A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 excessLow2TermBody i (pairT q (pairT A B)) ≐
      monus (quo ((two * A) * (two * B)) (pw q (succ i))) (two * B) *
        sg (quo A (pw q (succ i))) := by
  ipra_eval! [excessLow2TermBody, pw, quo]

theorem sgQuoLowBody_at (q A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 sgQuoLowBody i (pairT q (pairT A B)) ≐
      sg (quo A (pw q (succ i))) := by
  ipra_eval! [sgQuoLowBody, pw, quo]

theorem excessBandProfile_at (A B q : PTm n) :
    Γ ⊢[PRAAx] inst2 excessBandProfile q (pairT A B) ≐
      ap2 (sumF excessBandTermBody) (two * A) (pairT q (pairT A B)) := by
  ipra_eval! [excessBandProfile]

/-- For `1 ≤ b`, `sg(⌊A/b⌋) + sg(b ∸ A) = 1`. -/
private theorem sg_quo_add_sg_monus (A b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] sg (quo A b) + sg (monus b A) ≐ one := by
  have hb_pos := Common.pos_of_one_le hb
  ipra_cases (lt_or_le A b) as [hlt, hle] with [hb_pos]
  · have hq0 : _ ⊢[PRAAx] quo A b ≐ zero :=
      le_antisymm (Order.le_of_lt_succ
        (Division.quo_lt_of_lt_mul hb_pos (le_congr (.eqRefl _) (Common.mul_one_right b).eqSymm hlt)))
        (zero_le _)
    have hsg0 : _ ⊢[PRAAx] sg (quo A b) ≐ zero :=
      (Probability.MedianCounts.congrSg hq0).eqTrans Algebra.CubeRootTwo.sg_zero
    have hsg1 : _ ⊢[PRAAx] sg (monus b A) ≐ one := Totatives.sg_lt hlt
    exact (congrAdd hsg0 hsg1).eqTrans (zero_add one)
  · have hq1 : _ ⊢[PRAAx] le one (quo A b) :=
      Division.le_quo_of_mul_le hb_pos (le_congr (Common.mul_one_right b).eqSymm (.eqRefl _) hle)
    have hsg1 : _ ⊢[PRAAx] sg (quo A b) ≐ one :=
      (Probability.MedianCounts.congrSg (monus_zero _).eqSymm).eqTrans (Totatives.sg_lt hq1)
    have hsg0 : _ ⊢[PRAAx] sg (monus b A) ≐ zero := Totatives.sg_le hle
    exact (congrAdd hsg1 hsg0).eqTrans (add_zero one)

/-- For any prime `q`, `excess q ((2A)(2B)) (2B) (2A)` splits exactly into its
`q^{i+1} ≤ A` part and its `A < q^{i+1} ≤ 2A` band part. -/
theorem excess_two_split (A B q : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] excess q ((two * A) * (two * B)) (two * B) (two * A) ≐
      ap2 (sumF excessLow2TermBody) (two * A) (pairT q (pairT A B)) +
      ap2 (sumF excessBandTermBody) (two * A) (pairT q (pairT A B)) := by
  refine PairedSum.sum_add_of ?_
  ipra_enter [_hi] with [hq] using [subst_pairT]
  ipra_scope i _ Δ shifting [q, A, B]
  have hb1 : Δ ⊢[PRAAx] le one (pw q' (succ i)) :=
    pw_one_le (le_trans Common.one_le_two hq.andE₁) _
  let t : PTm (n + 1) := monus (quo ((two * A') * (two * B')) (pw q' (succ i))) (two * B')
  have hpart := sg_quo_add_sg_monus A' (pw q' (succ i)) hb1
  have hr : Δ ⊢[PRAAx] t * sg (quo A' (pw q' (succ i))) + t * sg (monus (pw q' (succ i)) A') ≐ t :=
    (mul_add t _ _).eqSymm.eqTrans ((congrMul (.eqRefl t) hpart).eqTrans (Common.mul_one_right t))
  exact (excess_at q' ((two * A') * (two * B')) (two * B') i).eqTrans
    (hr.eqSymm.eqTrans (congrAdd (excessLow2TermBody_at q' A' B' i).eqSymm
      (excessBandTermBody_at q' A' B' i).eqSymm))

/-- For `prime q` and `2A ≤ q`, `excessBandProfile q (A, B) = 0`. -/
theorem excessBandProfile_zero_of_le (A B q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hAq : Γ ⊢[PRAAx] le (two * A) q) :
    Γ ⊢[PRAAx] inst2 excessBandProfile q (pairT A B) ≐ zero := by
  refine (excessBandProfile_at A B q).eqTrans ?_
  refine sum_zero_of_bounded excessBandTermBody (pairT q (pairT A B)) (two * A) ?_
  ipra_enter [_hi] with [hq, hAq] using [subst_pairT]
  ipra_scope i _ Δ shifting [q, A, B]
  have hq1 : Δ ⊢[PRAAx] le one q' := le_trans Common.one_le_two hq.andE₁
  have hpow_ge : Δ ⊢[PRAAx] le (two * A') (pw q' (succ i)) :=
    le_trans hAq (le_congr (pw_one q') (.eqRefl _) (pw_le_pw_exp hq1 (Common.one_le_succ i)))
  have hb1 : Δ ⊢[PRAAx] le one (pw q' (succ i)) :=
    le_trans hq1 (le_congr (pw_one q') (.eqRefl _) (pw_le_pw_exp hq1 (Common.one_le_succ i)))
  have hpos := Common.pos_of_one_le hb1
  have hq_le : Δ ⊢[PRAAx] le (quo ((two * A') * (two * B')) (pw q' (succ i))) (two * B') := by
    ipra_cases (zero_or_succ A') as [hz, hsp] with [hb1, hpos, hpow_ge]
    · let Δ0 : List (Fm PTm (n + 1)) := (A' ≐ zero) :: Δ
      have h0 : Δ0 ⊢[PRAAx] (two * A') * (two * B') ≐ zero :=
        mul_eq_zero_of_left (mul_eq_zero_of_right hz)
      have hq0 : Δ0 ⊢[PRAAx] quo ((two * A') * (two * B')) (pw q' (succ i)) ≐ zero :=
        (congrAp2 quoF h0 (.eqRefl _)).eqTrans
          (le_antisymm (Order.le_of_lt_succ
            (Division.quo_lt_of_lt_mul hpos (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm
              (le_trans (le_refl one) hb1)))) (zero_le _))
      exact le_congr hq0.eqSymm (.eqRefl _) (zero_le _)
    · have h2A1 : (A' ≐ succ (pred A')) :: Δ ⊢[PRAAx] le one (two * A') := by
        have hA1 : (A' ≐ succ (pred A')) :: Δ ⊢[PRAAx] le one A' :=
          le_congr (.eqRefl one) hsp.eqSymm (Common.one_le_succ _)
        ipra_le sl hA1 + 𝔞 A'
      exact Common.mul_cancel_le h2A1
        (le_trans (mul_le_mul_right _ hpow_ge) (Division.mul_quo_le hpos))
  exact (excessBandTermBody_at q' A' B' i).eqTrans
    ((congrMul hq_le (.eqRefl _)).eqTrans (zero_mul _))

/-- Positivity of `unweightedExcessBand A B`. -/
theorem unweightedExcessBand_pos (A B : PTm n) :
    Γ ⊢[PRAAx] unweightedExcessBand A B ≐ succ (pred (unweightedExcessBand A B)) :=
  BinomialLcm.PE_pos excessBandProfile (succ (two * B)) (pairT A B)

/-- For every prime `q` and `A ≤ B`, `v_q(unweightedExcessBand A B) = excessBandProfile q (A, B)`. -/
theorem val_unweightedExcessBand_eq (A B q : PTm n)
    (hab : Γ ⊢[PRAAx] le A B) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] val q (unweightedExcessBand A B) ≐
      ap2 (sumF excessBandTermBody) (two * A) (pairT q (pairT A B)) := by
  have h2ab : Γ ⊢[PRAAx] le (two * A) (two * B) := mul_le_mul_left two hab
  have hval : Γ ⊢[PRAAx] val q (unweightedExcessBand A B) ≐
      inst2 excessBandProfile q (pairT A B) * sg (monus (succ (two * B)) q) := by
    refine (val_PE hq excessBandProfile (succ (two * B)) (pairT A B)).eqTrans ?_
    have hxe : Γ ⊢[PRAAx] inst2 (XE excessBandProfile) q (pairT A B) ≐
        inst2 excessBandProfile q (pairT A B) := by
      rw [inst2_XE]
      exact (congrMul (isP_of_prime hq) (.eqRefl _)).eqTrans (one_mul _)
    exact congrMul hxe (.eqRefl _)
  ipra_cases (lt_or_le (two * B) q) as [hbig, hsmall] with [hq, h2ab, hval]
  · have hsg : _ ⊢[PRAAx] sg (monus (succ (two * B)) q) ≐ zero := Totatives.sg_le hbig
    exact hval.eqTrans ((congrMul (.eqRefl _) hsg).eqTrans
      ((mul_zero _).eqTrans
        ((excessBandProfile_zero_of_le A B q hq (le_trans h2ab (le_of_lt hbig))).eqSymm.eqTrans
          (excessBandProfile_at A B q))))
  · have hsg : _ ⊢[PRAAx] sg (monus (succ (two * B)) q) ≐ one :=
      Totatives.sg_lt (Order.lt_succ_of_le hsmall)
    exact hval.eqTrans ((congrMul (.eqRefl _) hsg).eqTrans
      ((Common.mul_one_right _).eqTrans (excessBandProfile_at A B q)))

/-- Pointwise term bounds for `q^{i+1} ≤ A`:
- `4 · (⌊AB/b⌋ ∸ B) + 2B · sg(⌊A/b⌋) ≤ (⌊4AB/b⌋ ∸ 2B) · sg(⌊A/b⌋)`
- `(⌊4AB/b⌋ ∸ 2B) · sg(⌊A/b⌋) ≤ 4 · (⌊AB/b⌋ ∸ B) + (2B + 3) · sg(⌊A/b⌋)`. -/
theorem excess_low2_term_bounds (A B b : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx]
      le (num 4 * monus (quo (A * B) b) B + (two * B) * sg (quo A b))
         (monus (quo ((two * A) * (two * B)) b) (two * B) * sg (quo A b)) ⋏
      le (monus (quo ((two * A) * (two * B)) b) (two * B) * sg (quo A b))
         (num 4 * monus (quo (A * B) b) B + (two * B + num 3) * sg (quo A b)) := by
  have hb_pos := Common.pos_of_one_le hb
  have h4eq : Γ ⊢[PRAAx] (two * A) * (two * B) ≐ num 4 * (A * B) := by ipra_ring
  have hq4 := quo_four_bounds (A * B) b hb
  ipra_cases (lt_or_le A b) as [hlt, hle] with [hb_pos, h4eq, hq4]
  · have hq0 : _ ⊢[PRAAx] quo A b ≐ zero :=
      le_antisymm (Order.le_of_lt_succ
        (Division.quo_lt_of_lt_mul hb_pos (le_congr (.eqRefl _) (Common.mul_one_right b).eqSymm hlt)))
        (zero_le _)
    have hsg0 : _ ⊢[PRAAx] sg (quo A b) ≐ zero :=
      (Probability.MedianCounts.congrSg hq0).eqTrans Algebra.CubeRootTwo.sg_zero
    have hAB_le : lt A b :: Γ ⊢[PRAAx] le (quo (A * B) b) B := by
      ipra_cases (zero_or_succ B) as [hz, hsp] with [hb_pos, hlt]
      · let Γ0 : List (Fm PTm n) := (B ≐ zero) :: lt A b :: Γ
        have h0 : Γ0 ⊢[PRAAx] A * B ≐ zero := mul_eq_zero_of_right hz
        have hq0' : Γ0 ⊢[PRAAx] quo (A * B) b ≐ zero :=
          (congrAp2 quoF h0 (.eqRefl b)).eqTrans
            (le_antisymm (Order.le_of_lt_succ
              (Division.quo_lt_of_lt_mul hb_pos
                (le_congr (.eqRefl _) (Common.mul_one_right b).eqSymm (le_trans (le_refl one) hb.wk.wk))))
              (zero_le _))
        exact le_congr hq0'.eqSymm (.eqRefl _) (zero_le _)
      · have hAB_lt : _ ⊢[PRAAx] lt (A * B) (b * B) :=
          le_trans (le_congr (succ_eq_add_one _).eqSymm (succ_mul A B).eqSymm
              (add_le_add_left (A * B) (le_congr (.eqRefl one) hsp.eqSymm (Common.one_le_succ _))))
            (mul_le_mul_right B hlt)
        exact le_of_lt (Division.quo_lt_of_lt_mul hb_pos hAB_lt)
    have hl0 : _ ⊢[PRAAx] num 4 * monus (quo (A * B) b) B + (two * B) * sg (quo A b) ≐ zero :=
      (congrAdd (mul_eq_zero_of_right hAB_le) (mul_eq_zero_of_right hsg0)).eqTrans (zero_add zero)
    have hm0 : _ ⊢[PRAAx] monus (quo ((two * A) * (two * B)) b) (two * B) * sg (quo A b) ≐ zero :=
      mul_eq_zero_of_right hsg0
    have hr0 : _ ⊢[PRAAx] num 4 * monus (quo (A * B) b) B + (two * B + num 3) * sg (quo A b) ≐ zero :=
      (congrAdd (mul_eq_zero_of_right hAB_le) (mul_eq_zero_of_right hsg0)).eqTrans (zero_add zero)
    exact .andI
      (le_congr hl0.eqSymm hm0.eqSymm (le_refl zero))
      (le_congr hm0.eqSymm hr0.eqSymm (le_refl zero))
  · have hq1 : _ ⊢[PRAAx] le one (quo A b) :=
      Division.le_quo_of_mul_le hb_pos (le_congr (Common.mul_one_right b).eqSymm (.eqRefl _) hle)
    have hsg1 : _ ⊢[PRAAx] sg (quo A b) ≐ one :=
      (Probability.MedianCounts.congrSg (monus_zero _).eqSymm).eqTrans (Totatives.sg_lt hq1)
    have hB_le : _ ⊢[PRAAx] le B (quo (A * B) b) :=
      Division.le_quo_of_mul_le hb_pos (mul_le_mul_right B hle)
    have h2B_le : _ ⊢[PRAAx] le (two * B) (quo (num 4 * (A * B)) b) :=
      le_trans (by ipra_le 𝔞 B + 𝔞 B) (le_trans (mul_le_mul_left (num 4) hB_le) hq4.andE₁)
    have hQ := (eq_add_of_le hB_le).eqSymm
    have hQ4 := (eq_add_of_le h2B_le).eqSymm
    let Δge : List (Fm PTm n) := le b A :: Γ
    have hlo : Δge ⊢[PRAAx]
        le (num 4 * monus (quo (A * B) b) B + two * B)
           (monus (quo (num 4 * (A * B)) b) (two * B)) :=
      le_of_add_le_add_right (c := two * B)
        (le_congr
          ((by ipra_ring : Δge ⊢[PRAAx] num 4 * monus (quo (A * B) b) B + two * B + two * B ≐
              num 4 * (B + monus (quo (A * B) b) B)).eqTrans (congrMul (.eqRefl (num 4)) hQ)).eqSymm
          ((add_comm _ (two * B)).eqTrans hQ4).eqSymm
          hq4.andE₁)
    have hhi : Δge ⊢[PRAAx]
        le (monus (quo (num 4 * (A * B)) b) (two * B))
           (num 4 * monus (quo (A * B) b) B + (two * B + num 3)) :=
      le_of_add_le_add_right (c := two * B)
        (le_congr
          ((add_comm _ (two * B)).eqTrans hQ4).eqSymm
          ((by ipra_ring : Δge ⊢[PRAAx] num 4 * monus (quo (A * B) b) B + (two * B + num 3) + two * B ≐
              num 4 * (B + monus (quo (A * B) b) B) + num 3).eqTrans
            (congrAdd (congrMul (.eqRefl (num 4)) hQ) (.eqRefl (num 3)))).eqSymm
          hq4.andE₂)
    have hqeq : _ ⊢[PRAAx] quo ((two * A) * (two * B)) b ≐ quo (num 4 * (A * B)) b :=
      congrAp2 quoF h4eq (.eqRefl b)
    refine .andI ?_ ?_
    · exact le_congr
        (congrAdd (.eqRefl _) ((congrMul (.eqRefl _) hsg1).eqTrans (Common.mul_one_right _))).eqSymm
        ((congrMul (congrMonus hqeq (.eqRefl _)) hsg1).eqTrans (Common.mul_one_right _)).eqSymm hlo
    · exact le_congr
        ((congrMul (congrMonus hqeq (.eqRefl _)) hsg1).eqTrans (Common.mul_one_right _)).eqSymm
        (congrAdd (.eqRefl _) ((congrMul (.eqRefl _) hsg1).eqTrans (Common.mul_one_right _))).eqSymm hhi

/-- Exact prime-valuation doubling lower bound for `1 ≤ A ≤ B` and `prime q`:
`4 · v_q(E_tail(A, B)) + 2B · v_q(lcmu A) + v_q(excessBand A B) ≤ v_q(E_tail(2A, 2B))`. -/
theorem val_excessTail_doubling_lower (A B q : PTm n)
    (hab : Γ ⊢[PRAAx] le A B) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx]
      le (num 4 * val q (unweightedExcessTail A B) + two * B * val q (lcmu A) +
            val q (unweightedExcessBand A B))
         (val q (unweightedExcessTail (two * A) (two * B))) := by
  have h2ab : Γ ⊢[PRAAx] le (two * A) (two * B) := mul_le_mul_left two hab
  have hsum : Γ ⊢[PRAAx]
      le (num 4 * excess q (A * B) B (two * A) +
            two * B * ap2 (sumF sgQuoLowBody) (two * A) (pairT q (pairT A B)))
         (one * ap2 (sumF excessLow2TermBody) (two * A) (pairT q (pairT A B)) +
            zero * ap2 (sumF excessLow2TermBody) (two * A) (pairT q (pairT A B))) := by
    refine sum_weighted_pair_le FactorialLcm.excessBody sgQuoLowBody
      excessLow2TermBody excessLow2TermBody
      (num 4) (two * B) one zero
      (pairT (pairT q (A * B)) B) (pairT q (pairT A B))
      (pairT q (pairT A B)) (pairT q (pairT A B)) (two * A) ?_
    ipra_enter [hi] with [hq] using [subst_pairT, one, zero, two, num, PTm.subst_zero, PTm.subst_succ]
    have h0eq : (ConciseIPRA.PTm.app ConciseIPRA.PR.zero fun j =>
        Syn.subst (fun i => var i.succ) j.elim0) = (zero : PTm (n + 1)) := by
      unfold zero; congr; funext j; exact j.elim0
    rw [h0eq] at hi hq ⊢
    ipra_scope i _ Δ shifting [q, A, B]
    have hb1 : Δ ⊢[PRAAx] le one (pw q' (succ i)) :=
      pw_one_le (le_trans Common.one_le_two hq.andE₁) _
    have hpt := (excess_low2_term_bounds A' B' (pw q' (succ i)) hb1).andE₁
    have hlhs : Δ ⊢[PRAAx]
        num 4 * inst2 FactorialLcm.excessBody i (pairT (pairT q' (A' * B')) B') +
          two * B' * inst2 sgQuoLowBody i (pairT q' (pairT A' B')) ≐
        num 4 * monus (quo (A' * B') (pw q' (succ i))) B' +
          two * B' * sg (quo A' (pw q' (succ i))) :=
      congrAdd (congrMul (.eqRefl _) (excess_at q' (A' * B') B' i))
        (congrMul (.eqRefl _) (sgQuoLowBody_at q' A' B' i))
    have hrhs : Δ ⊢[PRAAx]
        one * inst2 excessLow2TermBody i (pairT q' (pairT A' B')) +
          zero * inst2 excessLow2TermBody i (pairT q' (pairT A' B')) ≐
        monus (quo ((two * A') * (two * B')) (pw q' (succ i))) (two * B') *
          sg (quo A' (pw q' (succ i))) :=
      ((congrAdd (one_mul _) (zero_mul _)).eqTrans (add_zero _)).eqTrans
        (excessLow2TermBody_at q' A' B' i)
    exact le_congr hlhs.eqSymm hrhs.eqSymm hpt
  have hsg_eq : Γ ⊢[PRAAx] ap2 (sumF sgQuoLowBody) (two * A) (pairT q (pairT A B)) ≐
      val q (lcmu A) := by
    refine Prf.eqTrans ?_ (sum_sg_quo_two_eq_val_lcmu q A hq)
    refine sum_congr_bounded sgQuoLowBody _ (pairT q (pairT A B)) (pairT q (pairT A A)) (two * A) ?_
    ipra_enter [_hi] using [subst_pairT]
    ipra_scope i _ Δ shifting [q, A, B]
    have hl := sgQuoLowBody_at (Γ := Δ) q' A' B' i
    have hr : Δ ⊢[PRAAx]
        inst2 (sg (quo (fstT (sndT (var 1))) (pw (fstT (var 1)) (succ (var 0))))) i
          (pairT q' (pairT A' A')) ≐ sg (quo A' (pw q' (succ i))) := by
      ipra_eval! [pw, quo]
    exact hl.eqTrans hr.eqSymm
  have hlow : Γ ⊢[PRAAx]
      le (num 4 * excess q (A * B) B A + two * B * val q (lcmu A))
         (ap2 (sumF excessLow2TermBody) (two * A) (pairT q (pairT A B))) :=
    le_congr
      (congrAdd (congrMul (.eqRefl _) (excess_extend_two A B q hq))
        (congrMul (.eqRefl _) hsg_eq))
      ((congrAdd (one_mul _) (zero_mul _)).eqTrans (add_zero _))
      hsum
  have hadd := add_le_add_right
    (ap2 (sumF excessBandTermBody) (two * A) (pairT q (pairT A B))) hlow
  exact le_congr
    (congrAdd
      (congrAdd (congrMul (.eqRefl _) (val_unweightedExcessTail_eq A B q hab hq).eqSymm)
        (.eqRefl _))
      (val_unweightedExcessBand_eq A B q hab hq).eqSymm)
    ((excess_two_split A B q hq).eqSymm.eqTrans
      (val_unweightedExcessTail_eq (two * A) (two * B) q h2ab hq).eqSymm)
    hadd

/-- Exact prime-valuation doubling upper bound for `1 ≤ A ≤ B` and `prime q`:
`v_q(E_tail(2A, 2B)) ≤ 4 · v_q(E_tail(A, B)) + (2B + 3) · v_q(lcmu A) + v_q(excessBand A B)`. -/
theorem val_excessTail_doubling_upper (A B q : PTm n)
    (hab : Γ ⊢[PRAAx] le A B) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx]
      le (val q (unweightedExcessTail (two * A) (two * B)))
         (num 4 * val q (unweightedExcessTail A B) + (two * B + num 3) * val q (lcmu A) +
            val q (unweightedExcessBand A B)) := by
  have h2ab : Γ ⊢[PRAAx] le (two * A) (two * B) := mul_le_mul_left two hab
  have hsum : Γ ⊢[PRAAx]
      le (one * ap2 (sumF excessLow2TermBody) (two * A) (pairT q (pairT A B)) +
            zero * ap2 (sumF excessLow2TermBody) (two * A) (pairT q (pairT A B)))
         (num 4 * excess q (A * B) B (two * A) +
            (two * B + num 3) * ap2 (sumF sgQuoLowBody) (two * A) (pairT q (pairT A B))) := by
    refine sum_weighted_pair_le excessLow2TermBody excessLow2TermBody
      FactorialLcm.excessBody sgQuoLowBody
      one zero (num 4) (two * B + num 3)
      (pairT q (pairT A B)) (pairT q (pairT A B))
      (pairT (pairT q (A * B)) B) (pairT q (pairT A B)) (two * A) ?_
    ipra_enter [hi] with [hq] using [subst_pairT, one, zero, two, num, PTm.subst_zero, PTm.subst_succ]
    have h0eq : (ConciseIPRA.PTm.app ConciseIPRA.PR.zero fun j =>
        Syn.subst (fun i => var i.succ) j.elim0) = (zero : PTm (n + 1)) := by
      unfold zero; congr; funext j; exact j.elim0
    rw [h0eq] at hi hq ⊢
    ipra_scope i _ Δ shifting [q, A, B]
    have hb1 : Δ ⊢[PRAAx] le one (pw q' (succ i)) :=
      pw_one_le (le_trans Common.one_le_two hq.andE₁) _
    have hpt := (excess_low2_term_bounds A' B' (pw q' (succ i)) hb1).andE₂
    have hlhs : Δ ⊢[PRAAx]
        one * inst2 excessLow2TermBody i (pairT q' (pairT A' B')) +
          zero * inst2 excessLow2TermBody i (pairT q' (pairT A' B')) ≐
        monus (quo ((two * A') * (two * B')) (pw q' (succ i))) (two * B') *
          sg (quo A' (pw q' (succ i))) :=
      ((congrAdd (one_mul _) (zero_mul _)).eqTrans (add_zero _)).eqTrans
        (excessLow2TermBody_at q' A' B' i)
    have hrhs : Δ ⊢[PRAAx]
        num 4 * inst2 FactorialLcm.excessBody i (pairT (pairT q' (A' * B')) B') +
          (two * B' + num 3) * inst2 sgQuoLowBody i (pairT q' (pairT A' B')) ≐
        num 4 * monus (quo (A' * B') (pw q' (succ i))) B' +
          (two * B' + num 3) * sg (quo A' (pw q' (succ i))) :=
      congrAdd (congrMul (.eqRefl _) (excess_at q' (A' * B') B' i))
        (congrMul (.eqRefl _) (sgQuoLowBody_at q' A' B' i))
    exact le_congr hlhs.eqSymm hrhs.eqSymm hpt
  have hsg_eq : Γ ⊢[PRAAx] ap2 (sumF sgQuoLowBody) (two * A) (pairT q (pairT A B)) ≐
      val q (lcmu A) := by
    refine Prf.eqTrans ?_ (sum_sg_quo_two_eq_val_lcmu q A hq)
    refine sum_congr_bounded sgQuoLowBody _ (pairT q (pairT A B)) (pairT q (pairT A A)) (two * A) ?_
    ipra_enter [_hi] using [subst_pairT]
    ipra_scope i _ Δ shifting [q, A, B]
    have hl := sgQuoLowBody_at (Γ := Δ) q' A' B' i
    have hr : Δ ⊢[PRAAx]
        inst2 (sg (quo (fstT (sndT (var 1))) (pw (fstT (var 1)) (succ (var 0))))) i
          (pairT q' (pairT A' A')) ≐ sg (quo A' (pw q' (succ i))) := by
      ipra_eval! [pw, quo]
    exact hl.eqTrans hr.eqSymm
  have hlow : Γ ⊢[PRAAx]
      le (ap2 (sumF excessLow2TermBody) (two * A) (pairT q (pairT A B)))
         (num 4 * excess q (A * B) B A + (two * B + num 3) * val q (lcmu A)) :=
    le_congr
      ((congrAdd (one_mul _) (zero_mul _)).eqTrans (add_zero _))
      (congrAdd (congrMul (.eqRefl _) (excess_extend_two A B q hq))
        (congrMul (.eqRefl _) hsg_eq))
      hsum
  have hadd := add_le_add_right
    (ap2 (sumF excessBandTermBody) (two * A) (pairT q (pairT A B))) hlow
  exact le_congr
    ((excess_two_split A B q hq).eqSymm.eqTrans
      (val_unweightedExcessTail_eq (two * A) (two * B) q h2ab hq).eqSymm)
    (congrAdd
      (congrAdd (congrMul (.eqRefl _) (val_unweightedExcessTail_eq A B q hab hq).eqSymm)
        (.eqRefl _))
      (val_unweightedExcessBand_eq A B q hab hq).eqSymm)
    hadd

-- ============================================================================
-- Section 4: Exact integer divisibility & order doubling sandwich
-- ============================================================================

/-- Exact integer divisibility lower bound for all `A ≤ B`:
`E_tail(A, B)^4 · (lcmu A)^{2B} · excessBand A B ∣ E_tail(2A, 2B)`. -/
theorem excessTail_doubling_dvd_lower (A B : PTm n)
    (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] dvd
      (pw (unweightedExcessTail A B) (num 4) * pw (lcmu A) (two * B) *
        unweightedExcessBand A B)
      (unweightedExcessTail (two * A) (two * B)) := by
  have hE1_pos := projectedProduct_one_pos (Γ := Γ) excessOnlyProfile A B
  have hL_pos := lcmu_pos (Γ := Γ) A
  have hB_pos := unweightedExcessBand_pos (Γ := Γ) A B
  have hE2_pos := projectedProduct_one_pos (Γ := Γ) excessOnlyProfile (two * A) (two * B)
  have hLHS_pos := pos_mul' (pos_mul' (pw_pos' hE1_pos (num 4)) (pw_pos' hL_pos (two * B))) hB_pos
  refine dvd_of_all_val_le hLHS_pos hE2_pos (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  let As := Syn.shift A
  let Bs := Syn.shift B
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have habs : Δ ⊢[PRAAx] le As Bs := (Order.shift_le hab).wk
  have hl_eq : Syn.shift (pw (unweightedExcessTail A B) (num 4) * pw (lcmu A) (two * B) *
        unweightedExcessBand A B) =
      pw (unweightedExcessTail As Bs) (num 4) * pw (lcmu As) (two * Bs) *
        unweightedExcessBand As Bs := by
    simp [As, Bs, Syn.shift, pw, lcmu, unweightedExcessTail, unweightedExcessBand,
      projectedProduct, subst_ap2, subst_pairT, num, two, one]
  have hr_eq : Syn.shift (unweightedExcessTail (two * A) (two * B)) =
      unweightedExcessTail (two * As) (two * Bs) := by
    simp [As, Bs, Syn.shift, unweightedExcessTail, projectedProduct, subst_ap2, subst_pairT, two, one]
  rw [hl_eq, hr_eq]
  have hE1p := projectedProduct_one_pos (Γ := Δ) excessOnlyProfile As Bs
  have hLp := lcmu_pos (Γ := Δ) As
  have hBp := unweightedExcessBand_pos (Γ := Δ) As Bs
  have hvl : Δ ⊢[PRAAx]
      val (var 0) (pw (unweightedExcessTail As Bs) (num 4) * pw (lcmu As) (two * Bs) *
        unweightedExcessBand As Bs) ≐
      num 4 * val (var 0) (unweightedExcessTail As Bs) +
        two * Bs * val (var 0) (lcmu As) +
        val (var 0) (unweightedExcessBand As Bs) :=
    (ValuationMul.val_mul hq (pos_mul' (pw_pos' hE1p (num 4)) (pw_pos' hLp (two * Bs))) hBp).eqTrans
      (congrAdd
        ((ValuationMul.val_mul hq (pw_pos' hE1p (num 4)) (pw_pos' hLp (two * Bs))).eqTrans
          (congrAdd (val_pw_eq hq hE1p (num 4)) (val_pw_eq hq hLp (two * Bs))))
        (.eqRefl _))
  exact le_congr hvl.eqSymm (.eqRefl _) (val_excessTail_doubling_lower As Bs (var 0) habs hq)

/-- Exact integer divisibility upper bound for all `A ≤ B`:
`E_tail(2A, 2B) ∣ E_tail(A, B)^4 · (lcmu A)^{2B + 3} · excessBand A B`. -/
theorem excessTail_doubling_dvd_upper (A B : PTm n)
    (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] dvd
      (unweightedExcessTail (two * A) (two * B))
      (pw (unweightedExcessTail A B) (num 4) * pw (lcmu A) (two * B + num 3) *
        unweightedExcessBand A B) := by
  have hE1_pos := projectedProduct_one_pos (Γ := Γ) excessOnlyProfile A B
  have hL_pos := lcmu_pos (Γ := Γ) A
  have hB_pos := unweightedExcessBand_pos (Γ := Γ) A B
  have hE2_pos := projectedProduct_one_pos (Γ := Γ) excessOnlyProfile (two * A) (two * B)
  have hRHS_pos :=
    pos_mul' (pos_mul' (pw_pos' hE1_pos (num 4)) (pw_pos' hL_pos (two * B + num 3))) hB_pos
  refine dvd_of_all_val_le hE2_pos hRHS_pos (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
  let As := Syn.shift A
  let Bs := Syn.shift B
  have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
  have habs : Δ ⊢[PRAAx] le As Bs := (Order.shift_le hab).wk
  have hl_eq : Syn.shift (unweightedExcessTail (two * A) (two * B)) =
      unweightedExcessTail (two * As) (two * Bs) := by
    simp [As, Bs, Syn.shift, unweightedExcessTail, projectedProduct, subst_ap2, subst_pairT, two, one]
  have hr_eq : Syn.shift (pw (unweightedExcessTail A B) (num 4) * pw (lcmu A) (two * B + num 3) *
        unweightedExcessBand A B) =
      pw (unweightedExcessTail As Bs) (num 4) * pw (lcmu As) (two * Bs + num 3) *
        unweightedExcessBand As Bs := by
    simp [As, Bs, Syn.shift, pw, lcmu, unweightedExcessTail, unweightedExcessBand,
      projectedProduct, subst_ap2, subst_pairT, num, two, one]
  rw [hl_eq, hr_eq]
  have hE1p := projectedProduct_one_pos (Γ := Δ) excessOnlyProfile As Bs
  have hLp := lcmu_pos (Γ := Δ) As
  have hBp := unweightedExcessBand_pos (Γ := Δ) As Bs
  have hvr : Δ ⊢[PRAAx]
      val (var 0) (pw (unweightedExcessTail As Bs) (num 4) * pw (lcmu As) (two * Bs + num 3) *
        unweightedExcessBand As Bs) ≐
      num 4 * val (var 0) (unweightedExcessTail As Bs) +
        (two * Bs + num 3) * val (var 0) (lcmu As) +
        val (var 0) (unweightedExcessBand As Bs) :=
    (ValuationMul.val_mul hq (pos_mul' (pw_pos' hE1p (num 4)) (pw_pos' hLp (two * Bs + num 3))) hBp).eqTrans
      (congrAdd
        ((ValuationMul.val_mul hq (pw_pos' hE1p (num 4)) (pw_pos' hLp (two * Bs + num 3))).eqTrans
          (congrAdd (val_pw_eq hq hE1p (num 4)) (val_pw_eq hq hLp (two * Bs + num 3))))
        (.eqRefl _))
  exact le_congr (.eqRefl _) hvr.eqSymm (val_excessTail_doubling_upper As Bs (var 0) habs hq)

/-- Order lower bound from `excessTail_doubling_dvd_lower`. -/
theorem excessTail_doubling_le_lower (A B : PTm n)
    (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] le
      (pw (unweightedExcessTail A B) (num 4) * pw (lcmu A) (two * B) *
        unweightedExcessBand A B)
      (unweightedExcessTail (two * A) (two * B)) :=
  dvd_le_of_pos (excessTail_doubling_dvd_lower A B hab)
    (projectedProduct_one_pos (Γ := Γ) excessOnlyProfile (two * A) (two * B))

/-- Order upper bound from `excessTail_doubling_dvd_upper`. -/
theorem excessTail_doubling_le_upper (A B : PTm n)
    (hab : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] le
      (unweightedExcessTail (two * A) (two * B))
      (pw (unweightedExcessTail A B) (num 4) * pw (lcmu A) (two * B + num 3) *
        unweightedExcessBand A B) :=
  dvd_le_of_pos (excessTail_doubling_dvd_upper A B hab)
    (pos_mul'
      (pos_mul'
        (pw_pos' (projectedProduct_one_pos (Γ := Γ) excessOnlyProfile A B) (num 4))
        (pw_pos' (lcmu_pos (Γ := Γ) A) (two * B + num 3)))
      (unweightedExcessBand_pos (Γ := Γ) A B))

end LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
