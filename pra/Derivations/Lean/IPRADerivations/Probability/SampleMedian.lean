import IPRADerivations.Probability.ProductPower
import IPRADerivations.Combinatorics.BinomialIdentities
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.Probability.Histogram
import IPRADerivations.Core.BinderTactics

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

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Probability.SampleMedian

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)
open LeanProofs.IPRA.Probability.ProductPower (TB SB Pr Sr TB_at SB_at pr_peel sr_peel peel_sum lin3 shift_mul'' shift_zero'
  shift_inst2' one_bound tb_zero)
open LeanProofs.IPRA.Probability.Lotus (vB inst2_vB)
open LeanProofs.IPRA.Probability.Expectation (inst2_mul')
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (congrEqb)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (eqb_succ_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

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
  refine .orE (zero_or_succ k) ?_ ?_
  · ipra_branch hk
    refine (congrMul (ind_le (k := k) (r := zero) (le_congr hk.eqSymm (.eqRefl _) (le_refl _)))
      (congrMul ((Combinatorics.BinomialTheorem.congrBinom (.eqRefl _) hk).eqTrans (binom_zero' _))
        (congrMul ((congrAp2 powF hk (.eqRefl _)).eqTrans (pw_zero _))
          ((congrAp2 powF (zero_monus _) (.eqRefl _)).eqTrans (pw_zero _))))).eqTrans (.eqTrans ?_ (eqb_of_eq hk.eqSymm).eqSymm)
    ipra_ring
  · ipra_branch h
    have hk := le_congr (.eqRefl (succ zero)) h.eqSymm (le_of_eq_add (d := pred k) (by ipra_ring))
    exact (congrMul (ind_gt hk) (.eqRefl _)).eqTrans ((zero_mul _).eqTrans (eqb_zero_of_lt hk).eqSymm)

theorem G_succ_zero (a c r : PTm n) : Γ ⊢[PRAAx] G a c (succ r) zero ≐ c * G a c r zero := by
  have i1 := ind_le (Γ := Γ) (zero_le (succ r))
  have i0 := ind_le (Γ := Γ) (zero_le r)
  have e1 : Γ ⊢[PRAAx] pw c (monus (succ r) zero) ≐ pw c r * c :=
    (congrAp2 powF (monus_zero _) (.eqRefl _)).eqTrans (pw_succ _ _)
  have e0 : Γ ⊢[PRAAx] pw c (monus r zero) ≐ pw c r := congrAp2 powF (monus_zero _) (.eqRefl _)
  refine (congrMul i1 (congrMul (binom_zero' _) (congrMul (pw_zero _) e1))).eqTrans (.eqTrans ?_
    (congrMul (.eqRefl _) (congrMul i0 (congrMul (binom_zero' _) (congrMul (pw_zero _) e0)))).eqSymm)
  ipra_ring

theorem G_succ_succ (a c r k : PTm n) :
    Γ ⊢[PRAAx] G a c (succ r) (succ k) ≐ c * G a c r (succ k) + a * G a c r k := by
  have ea : Γ ⊢[PRAAx] pw a (succ k) ≐ pw a k * a := pw_succ _ _
  have em : Γ ⊢[PRAAx] monus (succ r) (succ k) ≐ monus r k := succ_monus_succ _ _
  refine .orE (lt_or_le k r) ?_ ?_
  · -- `k < r`: Pascal's rule, all guards are `1`.
    ipra_branch h with [ea, em]
    have g1 := ind_le (le_trans h (le_succ_self r))
    have g2 := ind_le h
    have g3 := ind_le (le_of_lt h)
    have er : (lt k r :: Γ) ⊢[PRAAx] monus r k ≐ succ (monus r (succ k)) := by
      refine (congrMonus (eq_add_of_le h) (.eqRefl _)).eqTrans (.eqTrans ?_ (add_monus' (succ (monus r (succ k))) k))
      exact congrMonus (by ipra_ring) (.eqRefl _)
    have pc := (congrAp2 powF er (.eqRefl _)).eqTrans (pw_succ c _)
    refine (congrMul g1 (congrMul (pascal_at h) (congrMul ea ((congrAp2 powF em (.eqRefl _)).eqTrans pc)))).eqTrans (.eqTrans ?_
      (congrAdd (congrMul (.eqRefl _) (congrMul g2 (congrMul (.eqRefl _) (congrMul ea (.eqRefl _)))))
        (congrMul (.eqRefl _) (congrMul g3 (congrMul (.eqRefl _) (congrMul (.eqRefl _) pc))))).eqSymm)
    ipra_ring
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
    · -- `r < k`: every term vanishes.
      ipra_branch h
      have z1 := ind_gt ((succ_monus_succ (succ r) k).eqTrans h)
      have z2 := ind_gt (lt_of_lt_of_le h (le_succ_self k))
      have z3 := ind_gt h
      refine (congrMul z1 (.eqRefl _)).eqTrans ((zero_mul _).eqTrans (.eqTrans ?_
        (congrAdd (congrMul (.eqRefl _) (congrMul z2 (.eqRefl _))) (congrMul (.eqRefl _) (congrMul z3 (.eqRefl _)))).eqSymm))
      ipra_ring
    · -- `r = k`: only `a G(r, r)` survives.
      ipra_branch h
      have g1 := ind_le (le_congr (congrSucc h) (.eqRefl _) (le_refl (succ r)))
      have z2 := ind_gt (le_congr (.eqRefl _) (congrSucc h) (le_refl (succ r)))
      have g3 := ind_le (le_congr h (.eqRefl _) (le_refl r))
      have b1 := (Combinatorics.BinomialTheorem.congrBinom (.eqRefl _) (congrSucc h.eqSymm)).eqTrans (binom_self' _)
      have b3 := (Combinatorics.BinomialTheorem.congrBinom (.eqRefl _) h.eqSymm).eqTrans (binom_self' _)
      have m0 := (congrAp2 powF ((congrMonus (.eqRefl _) h.eqSymm).eqTrans (monus_self _)) (.eqRefl c)).eqTrans (pw_zero _)
      refine (congrMul g1 (congrMul b1 (congrMul ea.wk2 ((congrAp2 powF em.wk2 (.eqRefl _)).eqTrans m0)))).eqTrans (.eqTrans ?_
        (congrAdd (congrMul (.eqRefl _) (congrMul z2 (.eqRefl _))) (congrMul (.eqRefl _) (congrMul g3 (congrMul b3
          (congrMul (.eqRefl _) m0))))).eqSymm)
      ipra_ring

/-! ## The count law on the product space -/

/-- An indicator value splits `[s + x = k]` for `x ≤ 1`. -/
theorem eqb_split {s x k : PTm n} (hx : Γ ⊢[PRAAx] le x one) :
    Γ ⊢[PRAAx] eqb (s + x) k ≐ monus one x * eqb s k + x * eqb (succ s) k := by
  refine .orE (zero_or_succ x) ?_ ?_
  · ipra_branch hz
    refine (congrEqb ((congrAdd (.eqRefl _) hz).eqTrans (add_zero _)) (.eqRefl _)).eqTrans (.eqTrans ?_
      (congrAdd (congrMul ((congrMonus (.eqRefl _) hz.eqSymm).eqSymm.eqTrans (monus_zero _)).eqSymm (.eqRefl _))
        (congrMul hz.eqSymm (.eqRefl _))))
    ipra_ring
  · ipra_branch hz with [hx]
    have z := le_antisymm ((succ_monus_succ (pred x) zero).eqSymm.eqTrans ((congrMonus hz.eqSymm (.eqRefl _)).eqTrans hx)) (zero_le _)
    have h1 := hz.eqTrans (congrSucc z)
    refine (congrEqb ((congrAdd (.eqRefl _) h1).eqTrans (succ_eq_add_one _).eqSymm) (.eqRefl _)).eqTrans (.eqTrans ?_
      (congrAdd (congrMul ((congrMonus (.eqRefl _) h1.eqSymm).eqSymm.eqTrans (monus_self _)).eqSymm (.eqRefl _))
        (congrMul h1.eqSymm (.eqRefl _))))
    ipra_ring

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
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_ht]
  refine (fB'_at w X _ _ _ _ _).eqTrans ?_
  exact (congrMul (.eqRefl _) (eqb_zero_of_gt (Order.lt_succ_of_le (zero_le _)))).eqTrans (mul_zero _)

theorem F'_succ (k r M x : PTm n) : Γ ⊢[PRAAx] Ft' w X (succ k) r M x ≐ Ft w X k r M x := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ht]
  refine (fB'_at w X _ _ _ _ _).eqTrans (.eqTrans ?_ (fB_at w X _ _ _ _ _).eqSymm)
  exact congrMul (.eqRefl _) (eqb_succ_succ _ _)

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
  have e : inst2 (vB2 w X) k (pairT (pairT a c) (pairT r (pairT M x))) =
      monus one (eqb (ap2 (sumF (fB w X)) (pw (fstT (sndT (sndT (pairT (pairT a c) (pairT r (pairT M x))))))
          (fstT (sndT (pairT (pairT a c) (pairT r (pairT M x)))))) (pairT k (sndT (pairT (pairT a c) (pairT r (pairT M x))))))
        (G (fstT (fstT (pairT (pairT a c) (pairT r (pairT M x))))) (sndT (fstT (pairT (pairT a c) (pairT r (pairT M x)))))
          (fstT (sndT (pairT (pairT a c) (pairT r (pairT M x))))) k)) := by simp [inst2]
  rw [e]
  have s : Γ ⊢[PRAAx] sndT (pairT (pairT a c) (pairT r (pairT M x))) ≐ pairT r (pairT M x) := snd_pair _ _
  have f : Γ ⊢[PRAAx] fstT (pairT (pairT a c) (pairT r (pairT M x))) ≐ pairT a c := fst_pair _ _
  have hr : Γ ⊢[PRAAx] fstT (sndT (pairT (pairT a c) (pairT r (pairT M x)))) ≐ r := s.fstE
  have hM : Γ ⊢[PRAAx] fstT (sndT (sndT (pairT (pairT a c) (pairT r (pairT M x))))) ≐ M :=
    s.sndE.fstE
  refine congrMonus (.eqRefl _) (congrEqb (congrAp2 _ (congrAp2 powF hr hM) (congrPairT (.eqRefl _) s)) ?_)
  exact G_congr f.fstE f.sndE hr (.eqRefl _)

/-- The violation count `V_B(r) = ∑_{k<B} [F_r(k) ≠ G(r, k)]`. -/
abbrev Vc (B a c r M x : PTm n) : PTm n := ap2 (sumF (vB2 w X)) B (pairT (pairT a c) (pairT r (pairT M x)))

theorem V_zero (B a c M x : PTm n) : Γ ⊢[PRAAx] Vc w X B a c zero M x ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_hk]
  refine (vB2_at w X _ _ _ _ _ _).eqTrans (AnalyticNumberTheory.EulerProduct.viol_of_eq ?_)
  exact (F_zero w X _ _ _).eqTrans (G_zero _ _ _).eqSymm

/-- The induction step for the violation count. -/
theorem V_succ {B r M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hX : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶ le (inst2 X (var 0) (Syn.shift x)) one))
    (hV : Γ ⊢[PRAAx] Vc w X B (ap2 (sumF (w * X)) M x) (ap2 (sumF (w * monus one X)) M x) r M x ≐ zero) :
    Γ ⊢[PRAAx] Vc w X B (ap2 (sumF (w * X)) M x) (ap2 (sumF (w * monus one X)) M x) (succ r) M x ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hk] with [hM, hX, hV] using [Syn.subst_subst]
  refine (vB2_at w X _ _ _ _ _ _).eqTrans (AnalyticNumberTheory.EulerProduct.viol_of_eq ?_)
  let A := ap2 (sumF (w * X)) (Syn.shift M) (Syn.shift x)
  let Cc := ap2 (sumF (w * monus one X)) (Syn.shift M) (Syn.shift x)
  have atk : ∀ {Δ' : List (Fm PTm (n + 1))} {k : PTm (n + 1)},
      (Δ' ⊢[PRAAx] Vc w X (Syn.shift B) A Cc (Syn.shift r) (Syn.shift M) (Syn.shift x) ≐ zero) →
      (Δ' ⊢[PRAAx] lt k (Syn.shift B)) → (Δ' ⊢[PRAAx] Ft w X k (Syn.shift r) (Syn.shift M) (Syn.shift x) ≐ G A Cc (Syn.shift r) k) :=
    fun hV hk => AnalyticNumberTheory.EulerProduct.eq_of_viol ((vB2_at w X _ _ _ _ _ _).eqSymm.eqTrans (sum_zero_elim _ hV hk))
  refine (F_succ (k := var 0) (r := Syn.shift r) w X hM (by simpa [Syn.shift, Syn.subst_subst] using hX)).eqTrans ?_
  refine .orE (zero_or_succ (var 0 : PTm (n + 1))) ?_ ?_
  · ipra_branch z with [hV, hk]
    have f0 := atk hV hk
    have f'0 : _ ⊢[PRAAx] Ft' w X (var 0) (Syn.shift r) (Syn.shift M) (Syn.shift x) ≐ zero :=
      (congrAp2 _ (.eqRefl _) (congrPairT z (.eqRefl _))).eqTrans (F'_zero w X _ _ _)
    have gz' := G_congr (.eqRefl A) (.eqRefl Cc) (.eqRefl (Syn.shift r)) z
    refine .eqTrans ?_ ((G_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) z).eqTrans (G_succ_zero A Cc (Syn.shift r))).eqSymm
    ipra_lc [A, Cc, Syn.shift] 𝔞 Cc * (natEq f0 + natEq gz') + 𝔞 A * natEq f'0
  · ipra_branch z with [hV, hk]
    have hk' := lt_of_lt_of_le (le_congr (.eqRefl _) z.eqSymm (le_refl _)) (le_of_lt hk)
    have f1 := atk hV hk
    have f0 := atk hV hk'
    have f' : _ ⊢[PRAAx] Ft' w X (var 0) (Syn.shift r) (Syn.shift M) (Syn.shift x) ≐
        Ft w X (pred (var 0)) (Syn.shift r) (Syn.shift M) (Syn.shift x) :=
      (congrAp2 _ (.eqRefl _) (congrPairT z (.eqRefl _))).eqTrans (F'_succ w X _ _ _ _)
    have gk' := G_congr (.eqRefl A) (.eqRefl Cc) (.eqRefl (Syn.shift r)) z
    refine .eqTrans ?_ ((G_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) z).eqTrans (G_succ_succ A Cc (Syn.shift r) (pred (var 0)))).eqSymm
    ipra_lc [A, Cc, Syn.shift] 𝔞 Cc * (natEq f1 + natEq gk') + 𝔞 A * (natEq f' + natEq f0)

/-- The binomial count law: `F_r(k) = ∑_{t<M^r} P_r(t) [S_r(t) = k] = [k ≤ r] C(r, k) a^k c^{r−k}` with
`a = ∑ w X`, `c = ∑ w (1 − X)`, for an indicator `X ≤ 1`. -/
theorem count_law {k r M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hX : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶ le (inst2 X (var 0) (Syn.shift x)) one)) :
    Γ ⊢[PRAAx] Ft w X k r M x ≐ G (ap2 (sumF (w * X)) M x) (ap2 (sumF (w * monus one X)) M x) r k := by
  refine AnalyticNumberTheory.EulerProduct.eq_of_viol ((vB2_at w X _ _ _ _ _ _).eqSymm.eqTrans
    (sum_zero_elim _ (N := succ k) ?_ (le_refl (succ k))))
  ipra_qfind_at r with (Vc w X (Syn.shift (succ k)) (ap2 (sumF (w * X)) (Syn.shift M) (Syn.shift x))
    (ap2 (sumF (w * monus one X)) (Syn.shift M) (Syn.shift x)) (var 0) (Syn.shift M) (Syn.shift x) ≐ zero)
    [Vc, subst_ap2, subst_pairT]
  · exact V_zero w X _ _ _ _ _
  · ipra_step [ih] with [hM, hX] using [Syn.subst_subst]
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
