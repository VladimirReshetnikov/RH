import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVectorSupport
import IPRADerivations.Foundations.ExponentOrder
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumTactics

/-! # Finite prime-power products, binary-exponent sums, and weighted valuation sums

General arithmetic-function infrastructure for lifting pointwise prime-power
divisibilities `p^{f(p, x)} ∣ M` (`p < N`) into:
1. Product divisibility `PrimePowerProduct.product f x N ∣ M`, prime-support
   bounds `below (product f x N) N`, and binary-exponent sum bounds
   `2^(∑_{p<N} [p prime] f(p, x)) ≤ product f x N ≤ M`.
2. Weighted prime-valuation sums `weightedValSum w N m z := ∑_{p<N} [p prime] v_p(m) w(p, z)`
   with exact code-congruence, `one`, multiplicativity (`mul`), power scaling (`pow`),
   divisibility monotonicity (`mono_of_dvd`), exact evaluation on `PrimePowerProduct.product`,
   lower bounds from `primewiseDvd`, and stabilization above `FactorialSupport.below m N`.

Placed strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.WeightedValuationSums

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm (dvd_of_all_val_le)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialSupport (below below_of_lt subst_below)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector
  (R R_pos inv_all f_pos f_zero f_one subst_dvd subst_isP subst_val reconstruct_of_below)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerProduct
  (body body_at product positive valuation subst_product)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation
  (val isP isP_01 isP_of_prime prime_of_isP exponent_le_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul
  (val_one val_mul val_congr val_zero_of_not_dvd)
open LeanProofs.IPRA.Foundations.ExponentOrder (exponent_le_of_unit_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Finite prime-power product divisibility and binary-exponent sums
-- ============================================================================

/-- `[i prime] · f(i, x)`, over `0 = i`, `1 = x`. -/
def exponentBody (f : PTm 2) : PTm 2 := isP (var 0) * f

theorem exponentBody_at (f : PTm 2) (i x : PTm n) :
    inst2 (exponentBody f) i x = isP i * inst2 f i x := by
  simp [exponentBody, inst2]

/-- `∑_{i<N} [i prime] · f(i, x)`. -/
def exponentSum (f : PTm 2) (N x : PTm n) : PTm n :=
  ap2 (sumF (exponentBody f)) N x

@[simp] theorem subst_exponentSum {m : ℕ} (f : PTm 2) (σ : Fin n → PTm m) (N x : PTm n) :
    Syn.subst σ (exponentSum f N x) = exponentSum f (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [exponentSum, subst_ap2]

/-- `∀ p < N, prime p → p^{f(p, x)} ∣ M`. -/
def primewiseDvd (f : PTm 2) (N x M : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    dvd (pw (var 0) (inst2 f (var 0) (Syn.shift x))) (Syn.shift M))

/-- Quantifier-free-body variant using `isP p ≐ one`. -/
def qfPrimewiseDvd (f : PTm 2) (N x M : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ (isP (var 0) ≐ one) ⟶
    dvd (pw (var 0) (inst2 f (var 0) (Syn.shift x))) (Syn.shift M))

ipra_subst primewiseDvd
ipra_subst qfPrimewiseDvd

theorem primewiseDvd_at {f : PTm 2} {N x M p : PTm n}
    (h : Γ ⊢[PRAAx] primewiseDvd f N x M)
    (hlt : Γ ⊢[PRAAx] lt p N) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] dvd (pw p (inst2 f p x)) M := by
  have hinst := Prf.allE p h
  simp only [Fm.subst_imp, subst_lt, subst_prime, subst_dvd, pw, subst_ap2, subst_inst2,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] at hinst
  exact (hinst.impE hlt).impE hp

theorem qfPrimewiseDvd_at {f : PTm 2} {N x M p : PTm n}
    (h : Γ ⊢[PRAAx] qfPrimewiseDvd f N x M)
    (hlt : Γ ⊢[PRAAx] lt p N) (hisp : Γ ⊢[PRAAx] isP p ≐ one) :
    Γ ⊢[PRAAx] dvd (pw p (inst2 f p x)) M := by
  have hinst := Prf.allE p h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_isP, pw, subst_ap2, subst_inst2,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hinst
  exact (hinst.impE hlt).impE hisp

theorem primewiseDvd_iff_qfPrimewiseDvd (f : PTm 2) (N x M : PTm n) :
    (Γ ⊢[PRAAx] primewiseDvd f N x M) ↔ (Γ ⊢[PRAAx] qfPrimewiseDvd f N x M) := by
  constructor
  · intro h
    unfold qfPrimewiseDvd
    ipra_enter [hlt, hisp] with [h]
    ipra_scope p sh Δ shifting [N, x, M]
    exact primewiseDvd_at h hlt (prime_of_isP hisp)
  · intro h
    unfold primewiseDvd
    ipra_enter [hlt, hp] with [h]
    ipra_scope p sh Δ shifting [N, x, M]
    exact qfPrimewiseDvd_at h hlt (isP_of_prime hp)

theorem product_one_le (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] le one (product f x N) :=
  Common.one_le_of_pos (positive f x N)

theorem below_product (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] below (product f x N) N := by
  unfold below
  ipra_enter [hp, hn]
  ipra_scope p sh Δ shifting [N, x]
  refine .impI ?_
  let Δ' := dvd p (product f x' N') :: Δ
  have h1 : Δ' ⊢[PRAAx] le one (val p (product f x' N')) :=
    exponent_le_of_dvd hp.andE₁.wk (positive f x' N')
      (dvd_congr_left (Common.pw_one p).eqSymm Prf.hyp0)
  have h0 : Δ' ⊢[PRAAx] val p (product f x' N') ≐ zero :=
    (valuation f x' N' hp.wk).andE₂.impE hn.wk
  exact not_succ_le_self zero Fm.bot (le_congr (.eqRefl one) h0 h1)

theorem product_dvd_of_primewiseDvd {f : PTm 2} {N x M : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] primewiseDvd f N x M) :
    Γ ⊢[PRAAx] dvd (product f x N) M := by
  refine dvd_of_all_val_le (positive f x N) (Common.pos_of_one_le hM) ?_
  ipra_enter [on] with [hM, hd]
  ipra_scope p sh Δ shifting [N, x, M]
  have hp : Δ ⊢[PRAAx] prime p := prime_of_isP on
  ipra_cases lt_or_le p N' as [hlt, hge] with [hM, hd, hp]
  · have hv : _ ⊢[PRAAx] val p (product f x' N') ≐ inst2 f p x' :=
      (valuation f x' N' hp).andE₁.impE hlt
    have hd_p := primewiseDvd_at hd hlt hp
    exact le_congr hv.eqSymm (.eqRefl _)
      (exponent_le_of_dvd hp.andE₁ (Common.pos_of_one_le hM) hd_p)
  · have hv : _ ⊢[PRAAx] val p (product f x' N') ≐ zero :=
      (valuation f x' N' hp).andE₂.impE hge
    exact le_congr hv.eqSymm (.eqRefl _) (zero_le _)

theorem product_le_of_primewiseDvd {f : PTm 2} {N x M : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] primewiseDvd f N x M) :
    Γ ⊢[PRAAx] le (product f x N) M :=
  dvd_le_of_pos (product_dvd_of_primewiseDvd hM hd) (Common.pos_of_one_le hM)

theorem two_pow_exponentSum_le_product (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] le (pw two (exponentSum f N x)) (product f x N) := by
  ipra_induct N using [pw, subst_ap2, subst_exponentSum, subst_product]
  · have hsum : Γ ⊢[PRAAx] exponentSum f zero x ≐ zero := sum_zero (exponentBody f) x
    have hprod : Γ ⊢[PRAAx] product f x zero ≐ one := prod_zero (body f) x
    exact le_congr ((congrAp2 powF hsum (.eqRefl two)).eqTrans (pw_zero two)).eqSymm
      hprod.eqSymm (le_refl one)
  · ipra_step [ih] using [pw, subst_ap2, subst_exponentSum, subst_product]
    ipra_scope j sh Δ shifting [x]
    have hsum : Δ ⊢[PRAAx] exponentSum f (succ j) x' ≐
        exponentSum f j x' + isP j * inst2 f j x' := by
      unfold exponentSum
      simpa only [exponentBody_at] using sum_succ' (Γ := Δ) (exponentBody f) j x'
    have hprod : Δ ⊢[PRAAx] product f x' (succ j) ≐
        product f x' j * pw j (isP j * inst2 f j x') := by
      unfold product
      simpa only [body_at] using prod_succ' (Γ := Δ) (body f) j x'
    have hlhs : Δ ⊢[PRAAx] pw two (exponentSum f (succ j) x') ≐
        pw two (exponentSum f j x') * pw two (isP j * inst2 f j x') :=
      (congrAp2 powF hsum (.eqRefl two)).eqTrans (pw_add _ _ _)
    refine le_congr hlhs.eqSymm hprod.eqSymm (Common.mul_le_mul ih ?_)
    ipra_cases isP_01 j as [hz, ho] with []
    · have hl : _ ⊢[PRAAx] pw two (isP j * inst2 f j x') ≐ one :=
        (congrAp2 powF (mul_eq_zero_of_left hz) (.eqRefl two)).eqTrans (pw_zero two)
      exact le_congr hl.eqSymm (f_zero hz).eqSymm (le_refl one)
    · have h2j : _ ⊢[PRAAx] le two j := (prime_of_isP ho).andE₁
      exact pw_le_pw (isP j * inst2 f j x') h2j

theorem exponentSum_le_of_primewiseDvd_two_pow {f : PTm 2} {N x M B : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hub : Γ ⊢[PRAAx] le M (pw two B))
    (hd : Γ ⊢[PRAAx] primewiseDvd f N x M) :
    Γ ⊢[PRAAx] le (exponentSum f N x) B :=
  exponent_le_of_unit_le
    (le_trans (two_pow_exponentSum_le_product f N x)
      (le_trans (product_le_of_primewiseDvd hM hd) hub))

theorem two_pow_sum_val_le_R (N m : PTm n) :
    Γ ⊢[PRAAx] le (pw two (exponentSum (val (var 0) (var 1)) N m)) (R N m) :=
  two_pow_exponentSum_le_product (val (var 0) (var 1)) N m

theorem two_pow_sum_val_le {N m : PTm n} (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (pw two (exponentSum (val (var 0) (var 1)) N m)) m :=
  le_trans (two_pow_sum_val_le_R N m)
    (dvd_le_of_pos (inv_all (N := N) (Common.pos_of_one_le hm)).andE₁
      (Common.pos_of_one_le hm))

-- ============================================================================
-- Section 2: Weighted prime-valuation sums
-- ============================================================================

/-- `[i prime] · f(i, fst z) · w(i, snd z)`, over `0 = i`, `1 = z`. -/
def weightedExponentBody (f w : PTm 2) : PTm 2 :=
  isP (var 0) * inst2 f (var 0) (fstT (var 1)) * inst2 w (var 0) (sndT (var 1))

/-- `∑_{i<N} [i prime] · f(i, x) · w(i, z)`. -/
def weightedExponentSum (f w : PTm 2) (N x z : PTm n) : PTm n :=
  ap2 (sumF (weightedExponentBody f w)) N (pairT x z)

/-- `[i prime] · v_i(fst z) · w(i, snd z)`, over `0 = i`, `1 = z`. -/
def weightedValBody (w : PTm 2) : PTm 2 :=
  isP (var 0) * val (var 0) (fstT (var 1)) * inst2 w (var 0) (sndT (var 1))

/-- `∑_{i<N} [i prime] · v_i(m) · w(i, z)`. -/
def weightedValSum (w : PTm 2) (N m z : PTm n) : PTm n :=
  ap2 (sumF (weightedValBody w)) N (pairT m z)

@[simp] theorem subst_weightedExponentSum {m : ℕ} (f w : PTm 2) (σ : Fin n → PTm m)
    (N x z : PTm n) :
    Syn.subst σ (weightedExponentSum f w N x z) =
      weightedExponentSum f w (Syn.subst σ N) (Syn.subst σ x) (Syn.subst σ z) := by
  simp only [weightedExponentSum, subst_ap2, subst_pairT]

@[simp] theorem subst_weightedValSum {m : ℕ} (w : PTm 2) (σ : Fin n → PTm m)
    (N a z : PTm n) :
    Syn.subst σ (weightedValSum w N a z) =
      weightedValSum w (Syn.subst σ N) (Syn.subst σ a) (Syn.subst σ z) := by
  simp only [weightedValSum, subst_ap2, subst_pairT]

theorem weightedExponentBody_at (f w : PTm 2) (i x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedExponentBody f w) i (pairT x z) ≐
      isP i * inst2 f i x * inst2 w i z := by
  have h1 : Syn.subst ![i, pairT x z] (isP (var 0)) = isP i := by
    simpa only [Syn.subst_var, Matrix.cons_val_zero] using
      FactorVector.subst_isP ![i, pairT x z] (var 0)
  have h2 : Syn.subst ![i, pairT x z] (inst2 f (var 0) (fstT (var 1))) =
      inst2 f i (fstT (pairT x z)) := by
    simp only [subst_inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h3 : Syn.subst ![i, pairT x z] (inst2 w (var 0) (sndT (var 1))) =
      inst2 w i (sndT (pairT x z)) := by
    simp only [subst_inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have heq : inst2 (weightedExponentBody f w) i (pairT x z) =
      isP i * inst2 f i (fstT (pairT x z)) * inst2 w i (sndT (pairT x z)) := by
    change Syn.subst ![i, pairT x z] (isP (var 0) * inst2 f (var 0) (fstT (var 1)) *
      inst2 w (var 0) (sndT (var 1))) = _
    rw [PTm.subst_mul, PTm.subst_mul, h1, h2, h3]
  rw [heq]
  exact congrMul (congrMul (.eqRefl _) (congrInst2 f (.eqRefl i) (fst_pair x z)))
    (congrInst2 w (.eqRefl i) (snd_pair x z))

theorem weightedValBody_at (w : PTm 2) (i m z : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedValBody w) i (pairT m z) ≐
      isP i * val i m * inst2 w i z := by
  have h1 : Syn.subst ![i, pairT m z] (isP (var 0)) = isP i := by
    simpa only [Syn.subst_var, Matrix.cons_val_zero] using
      FactorVector.subst_isP ![i, pairT m z] (var 0)
  have h2 : Syn.subst ![i, pairT m z] (val (var 0) (fstT (var 1))) =
      val i (fstT (pairT m z)) := by
    simp only [subst_val, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h3 : Syn.subst ![i, pairT m z] (inst2 w (var 0) (sndT (var 1))) =
      inst2 w i (sndT (pairT m z)) := by
    simp only [subst_inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have heq : inst2 (weightedValBody w) i (pairT m z) =
      isP i * val i (fstT (pairT m z)) * inst2 w i (sndT (pairT m z)) := by
    change Syn.subst ![i, pairT m z] (isP (var 0) * val (var 0) (fstT (var 1)) *
      inst2 w (var 0) (sndT (var 1))) = _
    rw [PTm.subst_mul, PTm.subst_mul, h1, h2, h3]
  rw [heq]
  exact congrMul (congrMul (.eqRefl _) (val_congr i (fst_pair m z)))
    (congrInst2 w (.eqRefl i) (snd_pair m z))

private theorem mul3_zero_left {a b c : PTm n} (ha : Γ ⊢[PRAAx] a ≐ zero) :
    Γ ⊢[PRAAx] a * b * c ≐ zero :=
  (congrMul (mul_eq_zero_of_left ha) (.eqRefl c)).eqTrans (zero_mul c)

private theorem mul3_zero_mid {a b c : PTm n} (hb : Γ ⊢[PRAAx] b ≐ zero) :
    Γ ⊢[PRAAx] a * b * c ≐ zero :=
  (congrMul (mul_eq_zero_of_right hb) (.eqRefl c)).eqTrans (zero_mul c)

theorem weightedValSum_congr_arg {w : PTm 2} {N m₁ m₂ z : PTm n}
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] weightedValSum w N m₁ z ≐ weightedValSum w N m₂ z :=
  congrAp2 (sumF (weightedValBody w)) (.eqRefl N) (congrPairT hm (.eqRefl z))

theorem weightedValSum_one (w : PTm 2) (N z : PTm n) :
    Γ ⊢[PRAAx] weightedValSum w N one z ≐ zero := by
  ipra_induct N using [subst_weightedValSum]
  · exact sum_zero _ _
  · ipra_step [ih] using [subst_weightedValSum]
    ipra_scope j sh Δ shifting [z]
    have hstep : Δ ⊢[PRAAx] weightedValSum w (succ j) one z' ≐
        weightedValSum w j one z' + inst2 (weightedValBody w) j (pairT one z') :=
      sum_succ' (weightedValBody w) j (pairT one z')
    have hterm : Δ ⊢[PRAAx] inst2 (weightedValBody w) j (pairT one z') ≐ zero := by
      refine (weightedValBody_at w j one z').eqTrans ?_
      ipra_cases isP_01 j as [hz, ho] with []
      · exact mul3_zero_left hz
      · exact mul3_zero_mid (val_one (prime_of_isP ho).andE₁)
    exact hstep.eqTrans ((congrAdd ih hterm).eqTrans (add_zero zero))

theorem weightedValSum_mul (w : PTm 2) (N : PTm n) {a b : PTm n} (z : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] weightedValSum w N (a * b) z ≐
      weightedValSum w N a z + weightedValSum w N b z := by
  ipra_induct N using [subst_weightedValSum, PTm.subst_mul]
  · exact (sum_zero _ _).eqTrans ((congrAdd (sum_zero _ _) (sum_zero _ _)).eqTrans (add_zero zero)).eqSymm
  · ipra_step [ih] with [ha, hb] using [subst_weightedValSum, PTm.subst_mul]
    ipra_scope j sh Δ shifting [a, b, z]
    have hs1 := sum_succ' (Γ := Δ) (weightedValBody w) j (pairT (a' * b') z')
    have hs2 := sum_succ' (Γ := Δ) (weightedValBody w) j (pairT a' z')
    have hs3 := sum_succ' (Γ := Δ) (weightedValBody w) j (pairT b' z')
    have hterm : Δ ⊢[PRAAx] inst2 (weightedValBody w) j (pairT (a' * b') z') ≐
        inst2 (weightedValBody w) j (pairT a' z') +
        inst2 (weightedValBody w) j (pairT b' z') := by
      refine (weightedValBody_at w j (a' * b') z').eqTrans
        (.eqTrans ?_ (congrAdd (weightedValBody_at w j a' z').eqSymm
          (weightedValBody_at w j b' z').eqSymm))
      ipra_cases isP_01 j as [hz, ho] with [ha, hb]
      · exact (mul3_zero_left hz).eqTrans
          ((congrAdd (mul3_zero_left hz) (mul3_zero_left hz)).eqTrans (add_zero zero)).eqSymm
      · have hvm := val_mul (prime_of_isP ho) (Common.pos_of_one_le ha) (Common.pos_of_one_le hb)
        exact (congrMul (congrMul (.eqRefl (isP j)) hvm) (.eqRefl (inst2 w j z'))).eqTrans
          ((congrMul (mul_add _ _ _) (.eqRefl _)).eqTrans (add_mul _ _ _))
    exact hs1.eqTrans ((congrAdd ih hterm).eqTrans
      ((by ipra_ring : Δ ⊢[PRAAx]
        (weightedValSum w j a' z' + weightedValSum w j b' z') +
          (inst2 (weightedValBody w) j (pairT a' z') +
           inst2 (weightedValBody w) j (pairT b' z')) ≐
        (weightedValSum w j a' z' + inst2 (weightedValBody w) j (pairT a' z')) +
          (weightedValSum w j b' z' + inst2 (weightedValBody w) j (pairT b' z'))).eqTrans
        (congrAdd hs2.eqSymm hs3.eqSymm)))

theorem weightedValSum_pow (w : PTm 2) (N : PTm n) {a : PTm n} (k z : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] weightedValSum w N (pw a k) z ≐ k * weightedValSum w N a z := by
  ipra_induct k using [pw, subst_ap2, subst_weightedValSum]
  · exact (weightedValSum_congr_arg (pw_zero a)).eqTrans
      ((weightedValSum_one w N z).eqTrans (zero_mul _).eqSymm)
  · ipra_step [ih] with [ha] using [pw, subst_ap2, subst_weightedValSum]
    ipra_scope j sh Δ shifting [N, a, z]
    have h1 := weightedValSum_congr_arg (Γ := Δ) (w := w) (N := N') (z := z') (pw_succ a' j)
    have h2 := weightedValSum_mul w N' z' (pw_one_le ha j) ha
    exact h1.eqTrans (h2.eqTrans ((congrAdd ih (.eqRefl _)).eqTrans
      ((congrAdd (.eqRefl _) (one_mul _).eqSymm).eqTrans
        ((add_mul _ _ _).eqSymm.eqTrans (congrMul (succ_eq_add_one j).eqSymm (.eqRefl _))))))

theorem weightedValSum_mono_of_dvd (w : PTm 2) (N : PTm n) {a b : PTm n} (z : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] dvd a b) :
    Γ ⊢[PRAAx] le (weightedValSum w N a z) (weightedValSum w N b z) := by
  have heq : Γ ⊢[PRAAx] b ≐ a * quo b a := factor_of_dvd hd
  have hqpos : Γ ⊢[PRAAx] le one (quo b a) :=
    Common.one_le_of_pos (FactorVector.pos_right (Common.pos_of_one_le hb) heq)
  have hsplit := (weightedValSum_congr_arg (w := w) (N := N) (z := z) heq).eqTrans
    (weightedValSum_mul w N z ha hqpos)
  exact le_of_eq_add hsplit

theorem weightedValSum_product (f w : PTm 2) (N x z : PTm n) :
    Γ ⊢[PRAAx] weightedValSum w N (product f x N) z ≐ weightedExponentSum f w N x z := by
  let P : Fm PTm (n + 1) :=
    ap2 (sumF (weightedValBody w)) (var 0)
      (pairT (product f (Syn.shift x) (Syn.shift N)) (Syn.shift z)) ≐
    ap2 (sumF (weightedExponentBody f w)) (var 0) (pairT (Syn.shift x) (Syn.shift z))
  refine qfIndUpTo_of_eq N P trivial ?_ ?_ ?_
  · simp only [P, weightedValSum, weightedExponentSum, Fm.subst_eq, subst_ap2, subst_pairT,
      subst_product, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
  · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, subst_product,
      Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
    exact (sum_zero _ _).eqTrans (sum_zero _ _).eqSymm
  · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, subst_product,
      subst_repl_shift, Syn.subst_var, Syn.repl_zero]
    let j : PTm (n + 1) := var 0
    let N' : PTm (n + 1) := Syn.shift N
    let x' : PTm (n + 1) := Syn.shift x
    let z' : PTm (n + 1) := Syn.shift z
    let Δ : List (Fm PTm (n + 1)) := lt j N' :: P :: Γ.map Fm.shift
    have hjN : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
    have ih' : Δ ⊢[PRAAx]
        ap2 (sumF (weightedValBody w)) j (pairT (product f x' N') z') ≐
        ap2 (sumF (weightedExponentBody f w)) j (pairT x' z') := Prf.hyp1
    have hstep1 := sum_succ' (Γ := Δ) (weightedValBody w) j (pairT (product f x' N') z')
    have hstep2 := sum_succ' (Γ := Δ) (weightedExponentBody f w) j (pairT x' z')
    have hterm : Δ ⊢[PRAAx] inst2 (weightedValBody w) j (pairT (product f x' N') z') ≐
        inst2 (weightedExponentBody f w) j (pairT x' z') := by
      refine (weightedValBody_at w j (product f x' N') z').eqTrans
        (.eqTrans ?_ (weightedExponentBody_at f w j x' z').eqSymm)
      ipra_cases isP_01 j as [hz, ho] with [hjN]
      · exact (mul3_zero_left hz).eqTrans (mul3_zero_left hz).eqSymm
      · have hp := prime_of_isP ho
        have hv := (valuation f x' N' hp).andE₁.impE hjN
        exact congrMul (congrMul (.eqRefl _) hv) (.eqRefl _)
    exact hstep1.eqTrans ((congrAdd ih' hterm).eqTrans hstep2.eqSymm)

theorem weightedValSum_lower_of_primewiseDvd (f w : PTm 2) {N x M z : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] primewiseDvd f N x M) :
    Γ ⊢[PRAAx] le (weightedExponentSum f w N x z) (weightedValSum w N M z) :=
  le_congr (weightedValSum_product f w N x z) (.eqRefl _)
    (weightedValSum_mono_of_dvd w N z (product_one_le f N x) hM
      (product_dvd_of_primewiseDvd hM hd))

private theorem weightedValSum_add_tail (w : PTm 2) {N m : PTm n} (d z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hbel : Γ ⊢[PRAAx] below m N) :
    Γ ⊢[PRAAx] weightedValSum w (N + d) m z ≐ weightedValSum w N m z := by
  ipra_induct d using [subst_weightedValSum, PTm.subst_add]
  · exact congrAp2 (sumF (weightedValBody w)) (add_zero N) (.eqRefl _)
  · ipra_step [ih] with [hm, hbel] using [subst_weightedValSum, PTm.subst_add]
    ipra_scope j sh Δ shifting [N, m, z]
    have hstep : Δ ⊢[PRAAx] weightedValSum w (N' + succ j) m' z' ≐
        weightedValSum w (N' + j) m' z' + inst2 (weightedValBody w) (N' + j) (pairT m' z') :=
      (congrAp2 (sumF (weightedValBody w)) (add_succ N' j) (.eqRefl _)).eqTrans
        (sum_succ' (weightedValBody w) (N' + j) (pairT m' z'))
    have hterm : Δ ⊢[PRAAx] inst2 (weightedValBody w) (N' + j) (pairT m' z') ≐ zero := by
      refine (weightedValBody_at w (N' + j) m' z').eqTrans ?_
      ipra_cases isP_01 (N' + j) as [hz, ho] with [hm, hbel]
      · exact mul3_zero_left hz
      · have hp := prime_of_isP ho
        have hnd : _ ⊢[PRAAx] neg (dvd (N' + j) m') :=
          FactorialSupport.below_at hbel hp (le_add_right N' j)
        exact mul3_zero_mid (val_zero_of_not_dvd hp.andE₁ (Common.pos_of_one_le hm) hnd)
    exact hstep.eqTrans ((congrAdd ih hterm).eqTrans (add_zero _))

theorem weightedValSum_stabilizes_of_below (w : PTm 2) {N N' m : PTm n} (z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hbel : Γ ⊢[PRAAx] below m N) (hle : Γ ⊢[PRAAx] le N N') :
    Γ ⊢[PRAAx] weightedValSum w N' m z ≐ weightedValSum w N m z := by
  have hN' : Γ ⊢[PRAAx] N' ≐ N + monus N' N := eq_add_of_le hle
  exact (congrAp2 (sumF (weightedValBody w)) hN' (.eqRefl _)).eqTrans
    (weightedValSum_add_tail w (monus N' N) z hm hbel)

#print axioms exponentBody_at
#print axioms subst_exponentSum
#print axioms primewiseDvd_at
#print axioms qfPrimewiseDvd_at
#print axioms primewiseDvd_iff_qfPrimewiseDvd
#print axioms product_one_le
#print axioms below_product
#print axioms product_dvd_of_primewiseDvd
#print axioms product_le_of_primewiseDvd
#print axioms two_pow_exponentSum_le_product
#print axioms exponentSum_le_of_primewiseDvd_two_pow
#print axioms two_pow_sum_val_le_R
#print axioms two_pow_sum_val_le
#print axioms weightedExponentBody_at
#print axioms weightedValBody_at
#print axioms weightedValSum_congr_arg
#print axioms weightedValSum_one
#print axioms weightedValSum_mul
#print axioms weightedValSum_pow
#print axioms weightedValSum_mono_of_dvd
#print axioms weightedValSum_product
#print axioms weightedValSum_lower_of_primewiseDvd
#print axioms weightedValSum_stabilizes_of_below

end LeanProofs.IPRA.AnalyticNumberTheory.WeightedValuationSums
