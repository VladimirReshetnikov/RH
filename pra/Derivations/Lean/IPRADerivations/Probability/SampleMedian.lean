import IPRADerivations.Probability.ProductPower
import IPRADerivations.Combinatorics.BinomialIdentities
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.Probability.Histogram
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# The binomial count law and the exact odd-sample median CDF

Packet: `probability/median_ipra_constructive_proofs`, Theorem `thm:sample-cdf`.

## The closed form

`G(r, k) = [k ≤ r] C(r, k) a^k c^{r−k}` (with a guard, so that no vanishing of `C(r, k)` above the
diagonal is needed) satisfies `G(0, k) = [k = 0]`, `G(r + 1, 0) = c G(r, 0)` and
`G(r + 1, k + 1) = c G(r, k + 1) + a G(r, k)` (`G_zero`, `G_succ_zero`, `G_succ_succ`, by Pascal's rule).

## The count law

On the `r`-fold product law of `Probability/ProductPower` (weights `P_r(t)`, sample sum `S_r(t)` of an
indicator `X ≤ 1`, `a = ∑ w X`, `c = ∑ w (1 − X)`), the count weights `F_r(k) = ∑_t P_r(t) [S_r(t) = k]`
(the pushforward of the product law along the count) satisfy `F_0(k) = [k = 0]` and
`F_{r+1}(k) = c F_r(k) + a F'_r(k)` with `F'_r(0) = 0`, `F'_r(k + 1) = F_r(k)` (`block_F`, `F_succ`, by
peeling the top coordinate and `eqb_split`). The two recurrences agree, so `F_r(k) = G(r, k)` for every
`k` (`count_law`): the induction on `r` is on the quantifier-free vanishing of the violation count
`∑_{k<B} [F_r(k) ≠ G(r, k)]` (`V_zero`, `V_succ`).

## The median CDF

`sample_cdf` (`thm:sample-cdf`): with `X(i) = [v_i ≤ v_j]`, `a = P_j`, `c = W − P_j`,
`∑_{t<M^N} P_N(t) [S_N(t) ≥ ⌊N/2⌋ + 1] = ∑_{k ≤ N} [k ≥ ⌊N/2⌋ + 1] C(N, k) P_j^k (W − P_j)^{N−k}`, by the
finite LOTUS along the count (`Histogram.lotus_bounded`, `S_N ≤ N` by `Sr_le`) and the count law. For odd
`N = 2n + 1`, `S_N ≥ n + 1` (at least `n + 1` observations are `≤ v_j`) is exactly `M_N ≤ v_j`.
-/

namespace LeanProofs.IPRA.Probability.SampleMedian

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)
open LeanProofs.IPRA.Probability.ProductPower (TB SB Pr Sr TB_at SB_at pr_peel sr_peel peel_sum lin3
  shift_inst2' one_bound tb_zero)
open LeanProofs.IPRA.Probability.Lotus (vB inst2_vB)
open LeanProofs.IPRA.Probability.Expectation (inst2_mul')
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (congrEqb)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (eqb_succ_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The guarded closed form -/

/-- `[k ≤ r]`. -/
abbrev ind (k r : PTm n) : PTm n := monus one (monus k r)

theorem ind_le {k r : PTm n} (h : Γ ⊢[PRAAx] le k r) : Γ ⊢[PRAAx] ind k r ≐ one :=
  (congrMonus (.eqRefl _) h).eqTrans (monus_zero _)

theorem ind_gt {k r : PTm n} (h : Γ ⊢[PRAAx] lt r k) : Γ ⊢[PRAAx] ind k r ≐ zero := by
  have e := eq_add_of_le h
  have m : Γ ⊢[PRAAx] monus k r ≐ succ (monus k (succ r)) :=
    (congrMonus e (.eqRefl _)).eqTrans ((congrMonus (by ipra_ring) (.eqRefl _)).eqTrans
      (add_monus' _ _))
  exact (congrMonus (.eqRefl _) m).eqTrans ((succ_monus_succ _ _).eqTrans (zero_monus _))

/-- `G(r, k) = [k ≤ r] C(r, k) a^k c^{r−k}`. -/
abbrev G (a c r k : PTm n) : PTm n := ind k r * (binom r k * (pw a k * pw c (monus r k)))

theorem G_zero (a c k : PTm n) : Γ ⊢[PRAAx] G a c zero k ≐ eqb zero k := by
  dsimp only [G]
  ipra_cases (zero_or_succ k) as hk
  · ipra_rw! [hk, ind_le (le_refl zero), binom_zero' zero, pw_zero a, zero_monus, pw_zero c, eqb_of_eq (.eqRefl zero)]
  · have hlt := Order.zero_lt_of_eq_succ hk
    ipra_rw! [ind_gt hlt, eqb_zero_of_lt hlt]

theorem G_succ_zero (a c r : PTm n) : Γ ⊢[PRAAx] G a c (succ r) zero ≐ c * G a c r zero := by
  dsimp only [G]
  ipra_rw! [ind_le (zero_le (succ r)), ind_le (zero_le r), binom_zero' (succ r), binom_zero' r,
    pw_zero a, monus_zero (succ r), monus_zero r, pw_succ c r]

theorem G_succ_succ (a c r k : PTm n) :
    Γ ⊢[PRAAx] G a c (succ r) (succ k) ≐ c * G a c r (succ k) + a * G a c r k := by
  dsimp only [G]
  ipra_cases (lt_or_le k r) as h
  · have er := Common.monus_of_eq (by ipra_alg with [eq_add_of_le h] : _ ⊢[PRAAx] r ≐ k + succ (monus r (succ k)))
    ipra_rw! [ind_le (le_trans h (le_succ_self r)), ind_le h, ind_le (le_of_lt h),
      pascal_at h, pw_succ a k, succ_monus_succ r k, er, pw_succ c]
  · ipra_cases (lt_or_eq_of_le h) as hr
    · ipra_rw! [ind_gt ((succ_monus_succ (succ r) k).eqTrans hr : _ ⊢[PRAAx] lt (succ r) (succ k)),
        ind_gt (lt_of_lt_of_le hr (le_succ_self k)), ind_gt hr]
    · ipra_rw [hr, succ_monus_succ k k, monus_self k]
      ipra_rw! [ind_le (le_refl (succ k)), ind_gt (le_refl (succ k)), ind_le (le_refl k),
        binom_self' (succ k), binom_self' k, pw_succ a k, pw_zero c]

/-! ## The count law on the product space -/

/-- An indicator value splits `[s + x = k]` for `x ≤ 1`. -/
theorem eqb_split {s x k : PTm n} (hx : Γ ⊢[PRAAx] le x one) :
    Γ ⊢[PRAAx] eqb (s + x) k ≐ monus one x * eqb s k + x * eqb (succ s) k := by
  ipra_cases (zero_or_succ x) as hz with [hx]
  · ipra_rw! [hz, add_zero, monus_zero]
  · have h1 := le_antisymm hx (Order.zero_lt_of_eq_succ hz)
    ipra_rw! [h1, (succ_eq_add_one s).eqSymm, monus_self one]

section Count

variable (w X : PTm 2)

/-- `P_r(t) [S_r(t) = k]`, over `0 = t`, `1 = ⟨k, ⟨r, ⟨M, x⟩⟩⟩` (the pushforward weight of the count). -/
abbrev fB : PTm 2 := vB (TB w) (SB X)
/-- `P_r(t) [S_r(t) + 1 = k]`. -/
abbrev fB' : PTm 2 := Syn.subst ![var 0, sndT (var 1)] (TB w) * eqb (succ (Syn.subst ![var 0, sndT (var 1)] (SB X))) (fstT (var 1))

/-- `F_r(k) = ∑_{t<M^r} P_r(t) [S_r(t) = k]`. -/
abbrev Ft (k r M x : PTm n) : PTm n := ap2 (sumF (fB w X)) (pw M r) (pairT k (pairT r (pairT M x)))
abbrev Ft' (k r M x : PTm n) : PTm n := ap2 (sumF (fB' w X)) (pw M r) (pairT k (pairT r (pairT M x)))

theorem fB_at (t k r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (fB w X) t (pairT k (pairT r (pairT M x))) ≐ Pr w r t M x * eqb (Sr X r t M x) k := by
  rw [inst2_vB]
  have s : Γ ⊢[PRAAx] sndT (pairT k (pairT r (pairT M x))) ≐ pairT r (pairT M x) := snd_pair _ _
  exact congrMul ((congrInst2 _ (.eqRefl _) s).eqTrans (TB_at w _ _ _ _))
    (congrEqb ((congrInst2 _ (.eqRefl _) s).eqTrans (SB_at X _ _ _ _)) (fst_pair _ _))

theorem fB'_at (t k r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (fB' w X) t (pairT k (pairT r (pairT M x))) ≐ Pr w r t M x * eqb (succ (Sr X r t M x)) k := by
  have e : inst2 (fB' w X) t (pairT k (pairT r (pairT M x))) =
      inst2 (TB w) t (sndT (pairT k (pairT r (pairT M x)))) *
        eqb (succ (inst2 (SB X) t (sndT (pairT k (pairT r (pairT M x)))))) (fstT (pairT k (pairT r (pairT M x)))) := by
    simp only [inst2, fB', PTm.subst_mul, subst_eqb, subst_fstT, ConciseIPRA.PTm.subst_succ, Syn.subst_subst]
    congr 1
    · congr 1; funext j; fin_cases j <;> simp
    · congr 1
      congr 2; funext j; fin_cases j <;> simp
  rw [e]
  have s : Γ ⊢[PRAAx] sndT (pairT k (pairT r (pairT M x))) ≐ pairT r (pairT M x) := snd_pair _ _
  exact congrMul ((congrInst2 _ (.eqRefl _) s).eqTrans (TB_at w _ _ _ _))
    (congrEqb (congrSucc ((congrInst2 _ (.eqRefl _) s).eqTrans (SB_at X _ _ _ _))) (fst_pair _ _))

/-- One block of `F_{r+1}(k)`: `∑_u P_{r+1}(a M^r + u) [S_{r+1} = k] = w_a (1 − X_a) F_r(k) + w_a X_a F'_r(k)`. -/
theorem block_F {a k r M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (ha : Γ ⊢[PRAAx] lt a M)
    (hX : Γ ⊢[PRAAx] le (inst2 X a x) one) :
    Γ ⊢[PRAAx] inst2 (BlockSum.blkB (fB w X)) a (pairT (pw M r) (pairT k (pairT (succ r) (pairT M x)))) ≐
      (inst2 w a x * monus one (inst2 X a x)) * Ft w X k r M x +
        ((inst2 w a x * inst2 X a x) * Ft' w X k r M x + zero * Ft w X k r M x) := by
  refine (BlockSum.blk_at _ _ _ _).eqTrans (lin3 (fB w X) (fB' w X) (fB w X) (offB (fB w X)) ?_)
  ipra_enter [hu] with [hM, ha, hX] using [shift_inst2']
  rw [inst2_offB]
  refine (congrInst2 _ (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans ((fB_at w X _ _ _ _ _).eqTrans ?_)
  refine (congrMul (pr_peel w hM ha hu) ((congrEqb (sr_peel X hM ha hu) (.eqRefl _)).eqTrans (eqb_split hX))).eqTrans ?_
  refine .eqTrans ?_ (congrAdd (congrMul (.eqRefl _) (fB_at w X _ _ _ _ _)) (congrAdd (congrMul (.eqRefl _) (fB'_at w X _ _ _ _ _))
    (congrMul (.eqRefl _) (fB_at w X _ _ _ _ _)))).eqSymm
  ipra_ring

/-- `F_{r+1}(k) = F_r(k) c + F'_r(k) a`, with `c = ∑ w (1 − X)`, `a = ∑ w X`. -/
theorem F_succ {k r M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hX : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶ le (inst2 X (var 0) (Syn.shift x)) one)) :
    Γ ⊢[PRAAx] Ft w X k (succ r) M x ≐ Ft w X k r M x * ap2 (sumF (w * monus one X)) M x +
      (Ft' w X k r M x * ap2 (sumF (w * X)) M x + zero * ap2 (sumF w) M x) := by
  refine (peel_sum (fB w X) r M _).eqTrans (lin3 (w * monus one X) (w * X) w _ ?_)
  ipra_enter [ha] with [hM]
  have hm : ∀ t : PTm (n + 1), inst2 (monus one X) (var 0) t = monus one (inst2 X (var 0) t) := fun _ => by simp [inst2]
  rw [inst2_mul', inst2_mul', hm]
  refine (block_F w X hM ha (.impE (by simpa [Syn.shift] using hX.allOpen.wk) ha)).eqTrans ?_
  ipra_ring

theorem F'_zero (r M x : PTm n) : Γ ⊢[PRAAx] Ft' w X zero r M x ≐ zero := by
  ipra_sum_zero using [Syn.shift]
  ipra_rw! [fB'_at, eqb_zero_of_gt (Order.lt_succ_of_le (zero_le _))]

theorem F'_succ (k r M x : PTm n) : Γ ⊢[PRAAx] Ft' w X (succ k) r M x ≐ Ft w X k r M x := by
  ipra_sum_congr using [Syn.shift]
  ipra_rw [fB'_at, fB_at, eqb_succ_succ]

theorem F_zero (k M x : PTm n) : Γ ⊢[PRAAx] Ft w X k zero M x ≐ eqb zero k := by
  refine (one_bound _ _ _).eqTrans ((fB_at w X _ _ _ _ _).eqTrans ?_)
  have p : Γ ⊢[PRAAx] Pr w zero zero M x ≐ one := (TB_at w _ _ _ _).eqSymm.eqTrans (tb_zero w M x)
  have sz : Γ ⊢[PRAAx] Sr X zero zero M x ≐ zero := sum_zero _ _
  exact (congrMul p (congrEqb sz (.eqRefl _))).eqTrans (one_mul _)

/-! ## `F = G` by induction on `r` -/

theorem G_congr {a a' c c' r r' k k' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hc : Γ ⊢[PRAAx] c ≐ c')
    (hr : Γ ⊢[PRAAx] r ≐ r') (hk : Γ ⊢[PRAAx] k ≐ k') : Γ ⊢[PRAAx] G a c r k ≐ G a' c' r' k' :=
  congrMul (congrMonus (.eqRefl _) (congrMonus hk hr))
    (congrMul (Combinatorics.BinomialTheorem.congrBinom hr hk)
      (congrMul (congrAp2 powF hk ha) (congrAp2 powF (congrMonus hr hk) hc)))

/-- The violation body `1 ∸ [F_r(k) = G(r, k)]`, over `0 = k`, `1 = ⟨⟨a, c⟩, ⟨r, ⟨M, x⟩⟩⟩`. -/
abbrev vB2 : PTm 2 :=
  monus one (eqb (ap2 (sumF (fB w X)) (pw (fstT (sndT (sndT (var 1)))) (fstT (sndT (var 1)))) (pairT (var 0) (sndT (var 1))))
    (G (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (var 0)))

theorem vB2_at (k a c r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (vB2 w X) k (pairT (pairT a c) (pairT r (pairT M x))) ≐
      monus one (eqb (Ft w X k r M x) (G a c r k)) := by
  simp [inst2]
  ipra_pair_simp

/-- The violation count `V_B(r) = ∑_{k<B} [F_r(k) ≠ G(r, k)]`. -/
abbrev Vc (B a c r M x : PTm n) : PTm n := ap2 (sumF (vB2 w X)) B (pairT (pairT a c) (pairT r (pairT M x)))

theorem V_zero (B a c M x : PTm n) : Γ ⊢[PRAAx] Vc w X B a c zero M x ≐ zero := by
  ipra_sum_zero using [Syn.shift]
  exact (vB2_at w X _ _ _ _ _ _).eqTrans
    (AnalyticNumberTheory.EulerProduct.viol_of_eq ((F_zero w X _ _ _).eqTrans (G_zero _ _ _).eqSymm))

/-- The induction step for the violation count. -/
theorem V_succ {B r M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hX : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶ le (inst2 X (var 0) (Syn.shift x)) one))
    (hV : Γ ⊢[PRAAx] Vc w X B (ap2 (sumF (w * X)) M x) (ap2 (sumF (w * monus one X)) M x) r M x ≐ zero) :
    Γ ⊢[PRAAx] Vc w X B (ap2 (sumF (w * X)) M x) (ap2 (sumF (w * monus one X)) M x) (succ r) M x ≐ zero := by
  ipra_sum_zero [hk] with [hM, hX, hV] using [Syn.subst_subst]
  refine (vB2_at w X _ _ _ _ _ _).eqTrans (AnalyticNumberTheory.EulerProduct.viol_of_eq ?_)
  let A := ap2 (sumF (w * X)) (Syn.shift M) (Syn.shift x)
  let Cc := ap2 (sumF (w * monus one X)) (Syn.shift M) (Syn.shift x)
  have atk : ∀ {Δ' : List (Fm PTm (n + 1))} {k : PTm (n + 1)},
      (Δ' ⊢[PRAAx] Vc w X (Syn.shift B) A Cc (Syn.shift r) (Syn.shift M) (Syn.shift x) ≐ zero) →
      (Δ' ⊢[PRAAx] lt k (Syn.shift B)) → (Δ' ⊢[PRAAx] Ft w X k (Syn.shift r) (Syn.shift M) (Syn.shift x) ≐ G A Cc (Syn.shift r) k) :=
    fun hV hk => AnalyticNumberTheory.EulerProduct.eq_of_viol ((vB2_at w X _ _ _ _ _ _).eqSymm.eqTrans (sum_zero_elim _ hV hk))
  have fs := F_succ (k := var 0) (r := Syn.shift r) (M := Syn.shift M) (x := Syn.shift x) w X hM
    (by simpa [Syn.shift, Syn.subst_subst] using hX)
  ipra_cases (zero_or_succ (var 0 : PTm (n + 1))) as z with [hV, hk, fs]
  · have f0 := atk hV hk
    have f'0 : _ ⊢[PRAAx] Ft' w X (var 0) (Syn.shift r) (Syn.shift M) (Syn.shift x) ≐ zero :=
      (congrAp2 _ (.eqRefl _) (congrPairT z (.eqRefl _))).eqTrans (F'_zero w X _ _ _)
    have gz := G_congr (.eqRefl A) (.eqRefl Cc) (.eqRefl (Syn.shift r)) z
    have gz' := G_congr (.eqRefl A) (.eqRefl Cc) (.eqRefl (succ (Syn.shift r))) z
    dsimp only [A, Cc] at f0 gz gz'
    ipra_alg with [fs, f0, f'0, gz, gz',
      G_succ_zero (ap2 (sumF (w * X)) (Syn.shift M) (Syn.shift x))
        (ap2 (sumF (w * monus one X)) (Syn.shift M) (Syn.shift x)) (Syn.shift r)]
  · have hk' := lt_of_lt_of_le (le_congr (.eqRefl _) z.eqSymm (le_refl _)) (le_of_lt hk)
    have f1 := atk hV hk; have f0 := atk hV hk'
    have f' : _ ⊢[PRAAx] Ft' w X (var 0) (Syn.shift r) (Syn.shift M) (Syn.shift x) ≐
        Ft w X (pred (var 0)) (Syn.shift r) (Syn.shift M) (Syn.shift x) :=
      (congrAp2 _ (.eqRefl _) (congrPairT z (.eqRefl _))).eqTrans (F'_succ w X _ _ _ _)
    have gz := G_congr (.eqRefl A) (.eqRefl Cc) (.eqRefl (Syn.shift r)) z
    have gz' := G_congr (.eqRefl A) (.eqRefl Cc) (.eqRefl (succ (Syn.shift r))) z
    dsimp only [A, Cc] at f1 f0 gz gz'
    ipra_alg with [fs, f1, f0, f', gz, gz',
      G_succ_succ (ap2 (sumF (w * X)) (Syn.shift M) (Syn.shift x))
        (ap2 (sumF (w * monus one X)) (Syn.shift M) (Syn.shift x)) (Syn.shift r) (pred (var 0))]

/-- The binomial count law: `F_r(k) = ∑_{t<M^r} P_r(t) [S_r(t) = k] = [k ≤ r] C(r, k) a^k c^{r−k}` with
`a = ∑ w X`, `c = ∑ w (1 − X)`, for an indicator `X ≤ 1`. -/
theorem count_law {k r M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hX : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶ le (inst2 X (var 0) (Syn.shift x)) one)) :
    Γ ⊢[PRAAx] Ft w X k r M x ≐ G (ap2 (sumF (w * X)) M x) (ap2 (sumF (w * monus one X)) M x) r k := by
  refine AnalyticNumberTheory.EulerProduct.eq_of_viol ((vB2_at w X _ _ _ _ _ _).eqSymm.eqTrans
    (sum_zero_elim _ (N := succ k) ?_ (le_refl (succ k))))
  ipra_induct r
  · exact V_zero w X _ _ _ _ _
  · ipra_step [ih] with [hM, hX] using [subst_ap2, subst_pairT, Syn.subst_subst]
    exact V_succ w X hM (by simpa [Syn.shift, Syn.subst_subst] using hX) ih

/-! ## The odd-sample median CDF -/

/-- `[j ≥ ⌊N/2⌋ + 1]`, over `0 = j`, `1 = ⟨N, ⟨M, x⟩⟩`. -/
abbrev gB : PTm 2 := Expectation.geI (succ (half (fstT (var 1)))) (var 0)

/-- The right side `[j ≥ ⌊N/2⌋ + 1] G(N, j)`, over `0 = j`, `1 = ⟨⟨a, c⟩, N⟩`. -/
abbrev hB : PTm 2 := Expectation.geI (succ (half (sndT (var 1)))) (var 0) *
  G (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (var 1)) (var 0)

/-- The sample count is at most the number of observations. -/
theorem Sr_le {r t M x : PTm n} (hX : Γ ⊢[PRAAx] Fm.all (le (inst2 X (var 0) (Syn.shift x)) one)) :
    Γ ⊢[PRAAx] le (Sr X r t M x) r := by
  refine le_congr (.eqRefl _) (AnalyticNumberTheory.SumPhi.sum_ones _ _)
    (Analysis.PowerSums.sum_le _ _ _ _ ?_)
  ipra_enter [_hi] with [hX] using [Syn.subst_subst]
  have e1 : ∀ p : PTm (n + 1), inst2 (one : PTm 2) (var 0) p = one := fun _ => by simp [inst2]
  rw [e1]
  refine le_congr (ProductPower.dB_at X _ _ _ _).eqSymm (.eqRefl _) ?_
  have hXs : (lt (var 0) (Syn.shift r) :: Γ.map Fm.shift) ⊢[PRAAx]
      Fm.all (le (inst2 X (var 0) (Syn.shift (Syn.shift x))) one) := by
    simpa [Syn.shift, Syn.subst_subst] using hX
  have hle : (lt (var 0) (Syn.shift r) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (inst2 X (ProductPower.dg (Syn.shift M) (var 0) (Syn.shift t)) (Syn.shift x)) one := by
    ipra_elim hXs at (ProductPower.dg (Syn.shift M) (var 0) (Syn.shift t))
  simpa [Syn.shift] using hle

theorem sample_cdf {N M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hX : Γ ⊢[PRAAx] Fm.all (le (inst2 X (var 0) (Syn.shift x)) one)) :
    Γ ⊢[PRAAx] ap2 (sumF (TB w * Lotus.gσ (SB X) gB)) (pw M N) (pairT N (pairT M x)) ≐
      ap2 (sumF hB) (succ N) (pairT (pairT (ap2 (sumF (w * X)) M x) (ap2 (sumF (w * monus one X)) M x)) N) := by
  have hXb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶ le (inst2 X (var 0) (Syn.shift x)) one) :=
    .allI (.impI hX.allOpen.wk)
  -- The count is at most `N`.
  have hr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw M N)) ⟶
      lt (inst2 (SB X) (var 0) (Syn.shift (pairT N (pairT M x)))) (Syn.shift (succ N))) := by
    ipra_enter [_ht] with [hX] using [Syn.subst_subst]
    exact lt_congr (SB_at X _ _ _ _).eqSymm (.eqRefl _)
      ((succ_monus_succ _ _).eqTrans (Sr_le X (by simpa [Syn.shift, Syn.subst_subst] using hX)))
  refine (Histogram.lotus_bounded (TB w) (SB X) gB hr).eqTrans ?_
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hk] with [hM, hXb] using [Syn.subst_subst]
  rw [Lotus.inst2_rB]
  have gL : ∀ t : PTm (n + 1), inst2 gB (var 0) (sndT t) =
      Expectation.geI (succ (half (fstT (sndT t)))) (var 0) := fun _ => by simp [inst2]
  have hR : ∀ a c N : PTm (n + 1), inst2 hB (var 0) (pairT (pairT a c) N) =
      Expectation.geI (succ (half (sndT (pairT (pairT a c) N)))) (var 0) *
        G (fstT (fstT (pairT (pairT a c) N))) (sndT (fstT (pairT (pairT a c) N)))
          (sndT (pairT (pairT a c) N)) (var 0) := fun _ _ _ => by simp [inst2]
  rw [gL, hR]
  refine congrMul (congrMonus (.eqRefl _) (congrMonus (congrSucc (congrAp1 _
      ((snd_pair _ _).fstE.eqTrans (snd_pair _ _).eqSymm))) (.eqRefl _))) ?_
  refine (congrAp2 _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))).eqTrans
    ((count_law w X hM (by simpa [Syn.shift, Syn.subst_subst] using hXb)).eqTrans ?_)
  exact G_congr (fst_pair _ _).fstE.eqSymm (fst_pair _ _).sndE.eqSymm (snd_pair _ _).eqSymm (.eqRefl _)

end Count

end LeanProofs.IPRA.Probability.SampleMedian
