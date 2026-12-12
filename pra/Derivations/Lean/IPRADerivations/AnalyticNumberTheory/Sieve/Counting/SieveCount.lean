import IPRADerivations.AnalyticNumberTheory.Primes.Progressions.BrunCounting
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus

/-!
# Counting a progression inside the multiples of `l` (the sieve counting step)

Packet: `analytic-number-theory/prime_distribution_ipra`, `paper/sections/05_sieve.tex`, `eq:crt-count`: "For
`l = [d, e]`, we have `gcd(l, q) = 1`. The simultaneous conditions `n ≡ a (mod q)` and `l ∣ n` select one residue
class modulo `ql`. Counting that class in `1, …, x` gives `#{…} = x/(ql) + r_l`, `|r_l| ≤ 1`."

For `q ≥ 1`, `l ≥ 1`, `gcd(l, q) = 1` and `gcd(a, q) = 1`, with the window `0 ≤ n < X` and

  `C(X) = Σ_{n<X} [n ≡ a (mod q)] [l ∣ n]`,

the two cleared inequalities are `q l · C(X) ≤ X + q l` (`count_le`) and `X ≤ q l · C(X) + q l` (`count_ge`).
For `q ≥ 2` the residue `a` is a unit modulo `q`, so the term `n = 0` is not counted and the window `1 ≤ n ≤ x` is
`X = x + 1`; for `q = 1` every `n` is in the class, the term `n = 0` included.

* `cls_pt`: the summand depends only on `n mod q l` (`Multiplicative.rem_rem_mul`), so `C` is a
  `BrunCounting` sum for the modulus `q l`;
* `ri_pt`, `reindex_eq`, `cM_eq`: over one period the multiples `t = l j` are reindexed by `j < q`;
* `h_pt`: `[l j ≡ a (mod q)] = [j = b]` for `j < q`, where `b = res l q a` is the representative with
  `l b ≡ a` (`PowerResidue.ind_transport`); the Chinese remainder theorem is used only in this explicit form;
* `rho_one`: the class has exactly one element in a period, `ρ = 1` (`Core/Fubini.sum_delta`);
* `count_le`, `count_ge`: `BrunCounting.count_upper`, `count_lower` at `ρ = 1`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SieveCount

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.BrunCounting (gB g_at A count_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (res res_lt ind_transport)
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimeModulus (pos_of_one_le two_le_of_ne)
open LeanProofs.IPRA.AnalyticNumberTheory.SumReindex (riB inst2_riB reindex_eq cM)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_rem_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionAssoc (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrEqb' zero_mul_l one_inst)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Bodies -/

/-- `[t ≡ a (mod q)] [l ∣ t]` over `0 = t`, `1 = ⟨q, ⟨l, a⟩⟩`. -/
abbrev fB : PTm 2 :=
  eqb (rem (var 0) (fstT (var 1))) (rem (sndT (sndT (var 1))) (fstT (var 1))) *
    eqb (rem (var 0) (fstT (sndT (var 1)))) zero

theorem inst2_fB (t p : PTm n) : inst2 fB t p =
    eqb (rem t (fstT p)) (rem (sndT (sndT p)) (fstT p)) * eqb (rem t (fstT (sndT p))) zero := by
  simp [inst2]

theorem fB_at (t q l a : PTm n) :
    Γ ⊢[PRAAx] inst2 fB t (pairT q (pairT l a)) ≐ eqb (rem t q) (rem a q) * eqb (rem t l) zero := by
  rw [inst2_fB]
  have f1 := fst_pair (Γ := Γ) q (pairT l a); have s1 := snd_pair (Γ := Γ) q (pairT l a)
  exact congrMul (congrEqb' (congrAp2 remF (.eqRefl _) f1) (congrAp2 remF s1.sndE f1))
    (congrEqb' (congrAp2 remF (.eqRefl _) s1.fstE) (.eqRefl _))

/-- `[l j ≡ a (mod q)]` over `0 = j`, `1 = ⟨l, ⟨q, a⟩⟩`. -/
abbrev hB : PTm 2 :=
  eqb (rem (fstT (var 1) * var 0) (fstT (sndT (var 1)))) (rem (sndT (sndT (var 1))) (fstT (sndT (var 1))))

theorem inst2_hB (j x : PTm n) : inst2 hB j x =
    eqb (rem (fstT x * j) (fstT (sndT x))) (rem (sndT (sndT x)) (fstT (sndT x))) := by
  simp [inst2]

theorem hB_at (j l q a : PTm n) :
    Γ ⊢[PRAAx] inst2 hB j (pairT l (pairT q a)) ≐ eqb (rem (l * j) q) (rem a q) := by
  rw [inst2_hB]
  have s1 := snd_pair (Γ := Γ) l (pairT q a)
  exact congrEqb' (congrAp2 remF (congrMul (fst_pair _ _) (.eqRefl _)) s1.fstE) (congrAp2 remF s1.sndE s1.fstE)

/-- The parameter of the count. -/
abbrev par (q l a : PTm n) : PTm n := pairT q (pairT l a)

/-- `C(X) = Σ_{n<X} [n ≡ a (mod q)] [l ∣ n]`, as a `BrunCounting` sum for the modulus `q l`. -/
abbrev cnt (X q l a : PTm n) : PTm n := A fB X (succ (pred (q * l))) (par q l a)

/-! ## Arithmetic helpers -/

alias pos_mul := Common.pos_mul

alias pred_lt := Common.pred_lt

alias mul_one'' := Common.mul_one_right

theorem shift_res0 (l q a : PTm n) : Syn.shift (res l q a) = res (Syn.shift l) (Syn.shift q) (Syn.shift a) := by
  ipra_ind_simp [Syn.shift, subst_eqb, subst_ex2, subst_ap2, Bezout.subst_cur]

/-- `X R + D R = X + D` for `R = 1`. -/
theorem one_fold {X D R : PTm n} (h : Γ ⊢[PRAAx] R ≐ one) : Γ ⊢[PRAAx] X * R + D * R ≐ X + D := by
  ipra_lc (𝔞 X + 𝔞 D) * natEq h

/-- `D C + D R = D C + D` for `R = 1`. -/
theorem one_fold' {C D R : PTm n} (h : Γ ⊢[PRAAx] R ≐ one) : Γ ⊢[PRAAx] D * C + D * R ≐ D * C + D := by
  ipra_lc 𝔞 D * natEq h

/-! ## The summand -/

/-- The summand of `C` at `t`: it depends only on `t mod q l`. -/
theorem cls_pt {q l a D : PTm n} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hl : Γ ⊢[PRAAx] l ≐ succ (pred l))
    (hD : Γ ⊢[PRAAx] D ≐ q * l) (t : PTm n) :
    Γ ⊢[PRAAx] inst2 (gB fB) t (pairT D (par q l a)) ≐ eqb (rem t q) (rem a q) * eqb (rem t l) zero := by
  have rr := rem_rem_mul hq hl t
  exact (g_at fB t D _).eqTrans ((fB_at _ q l a).eqTrans
    (congrMul (congrEqb' ((congrAp2 remF (congrAp2 remF (.eqRefl _) hD) (.eqRefl _)).eqTrans rr.andE₁) (.eqRefl _))
      (congrEqb' ((congrAp2 remF (congrAp2 remF (.eqRefl _) hD) (.eqRefl _)).eqTrans rr.andE₂) (.eqRefl _))))

/-- The summand in the form `[l ∣ t] h(t / l)`. -/
theorem ri_pt {q l a : PTm n} (hl : Γ ⊢[PRAAx] l ≐ succ (pred l)) (t : PTm n) :
    Γ ⊢[PRAAx] eqb (rem t q) (rem a q) * eqb (rem t l) zero ≐
      inst2 (riB hB) t (pairT l (pairT l (pairT q a))) := by
  rw [inst2_riB]
  refine Prf.eqTrans (.orE (eq_or_ne (rem t l) zero) ?_ ?_)
    (congrMul (congrEqb' (congrAp2 remF (.eqRefl _) (fst_pair _ _)) (.eqRefl _))
      ((congrInst2 hB (congrAp2 quoF (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)).eqTrans (hB_at _ l q a))).eqSymm
  · exact (congrMul (congrEqb' (congrAp2 remF (eq_of_dvd' (hl.wk (ψ := rem t l ≐ zero))
      (Prf.hyp0 : ((rem t l ≐ zero) :: Γ) ⊢[PRAAx] dvd l t)) (.eqRefl _)) (.eqRefl _)) (.eqRefl _)).eqTrans (mul_comm _ _)
  · have z : (neg (rem t l ≐ zero) :: Γ) ⊢[PRAAx] eqb (rem t l) zero ≐ zero := eqb_of_ne Prf.hyp0
    exact (mul_eq_zero_of_right z).eqTrans (zero_mul_l z _).eqSymm

/-- There are `q` multiples of `l` below `q l`. -/
theorem cM_eq {q l D : PTm n} (hl : Γ ⊢[PRAAx] l ≐ succ (pred l)) (hD : Γ ⊢[PRAAx] D ≐ q * l) :
    Γ ⊢[PRAAx] cM D l ≐ q :=
  (count_multiples hl).eqTrans (quo_eq hl (by ipra_lc natEq hD) (pred_lt hl))

/-- `[l j ≡ a (mod q)] = [j = b]` for `j < q`, with `b = res l q a`. -/
theorem h_pt {q l a j : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hc : Γ ⊢[PRAAx] gcd l q ≐ one)
    (ha : Γ ⊢[PRAAx] gcd a q ≐ one) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] inst2 hB j (pairT l (pairT q a)) ≐ inst2 (dB one) j (pairT (res l q a) zero) := by
  refine (hB_at j l q a).eqTrans ((ind_transport hq ha).eqTrans ?_)
  rw [inst2_dB, one_inst]
  exact (congrMul (eqb_of_eq hc) ((congrEqb' (rem_small hj) (.eqRefl _)).eqTrans
    ((eqb_comm' _ _).eqTrans (congrEqb' (fst_pair _ _).eqSymm (.eqRefl _))))).eqTrans ((one_mul _).eqTrans (mul_one'' _).eqSymm)

/-! ## One element per period -/

/-- One period for `q ≥ 2`: `Σ_{j < q} [l j ≡ a (mod q)] = 1`. -/
theorem period_two {q l a : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hc : Γ ⊢[PRAAx] gcd l q ≐ one)
    (ha : Γ ⊢[PRAAx] gcd a q ≐ one) : Γ ⊢[PRAAx] ap2 (sumF hB) q (pairT l (pairT q a)) ≐ one := by
  have s5 := sum_delta (Γ := Γ) (one : PTm 2) (N := q) (c := res l q a) (x := zero) (res_lt hq)
  rw [one_inst] at s5
  refine (sum_congr_bounded hB (dB one) (pairT l (pairT q a)) (pairT (res l q a) zero) q (.allI (.impI ?_))).eqTrans s5
  rw [show Syn.shift (pairT l (pairT q a)) = pairT (Syn.shift l) (pairT (Syn.shift q) (Syn.shift a)) by simp [Syn.shift],
    show Syn.shift (pairT (res l q a) zero) = pairT (res (Syn.shift l) (Syn.shift q) (Syn.shift a)) zero by
      rw [shift_pairT, shift_res0]; simp [Syn.shift]]
  exact h_pt (by simpa [Fm.shift, Syn.shift] using hq.shift : Γ.map Fm.shift ⊢[PRAAx] _).wk
    (Gcd.shift_coprime hc).wk (Gcd.shift_coprime ha).wk Prf.hyp0

/-- One period for `q = 1`: the single term `j = 0`. -/
theorem period_one {q l a : PTm n} (e1 : Γ ⊢[PRAAx] q ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF hB) q (pairT l (pairT q a)) ≐ one :=
  (congrAp2 (sumF hB) e1 (.eqRefl _)).eqTrans ((sum_singleton hB _).eqTrans
    ((hB_at zero l q a).eqTrans (eqb_of_eq ((congrAp2 remF (.eqRefl _) e1).eqTrans
      ((AnalyticNumberTheory.Euler.rem_one _).eqTrans ((AnalyticNumberTheory.Euler.rem_one _).eqSymm.eqTrans (congrAp2 remF (.eqRefl _) e1.eqSymm)))))))

/-- `ρ = Σ_{t < q l} [t ≡ a (mod q)] [l ∣ t] = 1`. -/
theorem rho_one {q l a : PTm n} (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] l ≐ succ (pred l))
    (hc : Γ ⊢[PRAAx] gcd l q ≐ one) (ha : Γ ⊢[PRAAx] gcd a q ≐ one) :
    Γ ⊢[PRAAx] cnt (succ (pred (q * l))) q l a ≐ one := by
  have hqp : Γ ⊢[PRAAx] q ≐ succ (pred q) := pos_of_one_le hq
  have hD : Γ ⊢[PRAAx] succ (pred (q * l)) ≐ q * l := (pos_mul hqp hl).eqSymm
  refine (sum_congr_bounded (gB fB) (riB hB) (pairT (succ (pred (q * l))) (par q l a)) (pairT l (pairT l (pairT q a))) (succ (pred (q * l))) (.allI (.impI ?_))).eqTrans
    ((reindex_eq (Γ := Γ) hB (x := pairT l (pairT q a)) (succ (pred (q * l))) hl).eqTrans
      ((congrAp2 (sumF hB) (cM_eq hl hD) (.eqRefl _)).eqTrans
        (.orE (eq_or_ne q one) (period_one Prf.hyp0)
          (period_two (two_le_of_ne (hq.wk (ψ := neg (q ≐ one))) Prf.hyp0) (hc.wk (ψ := neg (q ≐ one))) (ha.wk (ψ := neg (q ≐ one)))))))
  have hqp' := MobiusBounds.shift_pos hqp; have hl' := MobiusBounds.shift_pos hl
  rw [show Syn.shift (pairT (succ (pred (q * l))) (par q l a)) = pairT (succ (pred (Syn.shift q * Syn.shift l))) (par (Syn.shift q) (Syn.shift l) (Syn.shift a)) by simp [Syn.shift],
    show Syn.shift (pairT l (pairT l (pairT q a))) = pairT (Syn.shift l) (pairT (Syn.shift l) (pairT (Syn.shift q) (Syn.shift a))) by simp [Syn.shift]]
  exact (cls_pt hqp'.wk hl'.wk (pos_mul hqp' hl').eqSymm.wk _).eqTrans (ri_pt hl'.wk _)

/-! ## The count -/

/-- The two cleared error bounds for a CRT progression. -/
theorem crt_count_bounds {q l a : PTm n} (X : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] l ≐ succ (pred l)) (hc : Γ ⊢[PRAAx] gcd l q ≐ one) (ha : Γ ⊢[PRAAx] gcd a q ≐ one) :
    Γ ⊢[PRAAx] le (q * l * cnt X q l a) (X + q * l) ⋏ le X (q * l * cnt X q l a + q * l) := by
  have hD := (pos_mul (pos_of_one_le hq) hl).eqSymm
  have r := rho_one hq hl hc ha
  have hDC := congrMul hD (.eqRefl (cnt X q l a))
  exact .andI (le_congr hDC ((one_fold r).eqTrans (congrAdd (.eqRefl _) hD)) (count_bounds (Γ := Γ) fB X (pred (q * l)) (par q l a)).andE₁)
    (le_congr ((congrMul (.eqRefl _) r).eqTrans (mul_one'' _)) ((one_fold' r).eqTrans (congrAdd hDC hD)) (count_bounds (Γ := Γ) fB X (pred (q * l)) (par q l a)).andE₂)

/-- `eq:crt-count`, upper half: `q l · C(X) ≤ X + q l`. -/
theorem count_le {q l a : PTm n} (X : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] l ≐ succ (pred l))
    (hc : Γ ⊢[PRAAx] gcd l q ≐ one) (ha : Γ ⊢[PRAAx] gcd a q ≐ one) :
    Γ ⊢[PRAAx] le (q * l * cnt X q l a) (X + q * l) :=
  (crt_count_bounds X hq hl hc ha).andE₁

/-- `eq:crt-count`, lower half: `X ≤ q l · C(X) + q l`. -/
theorem count_ge {q l a : PTm n} (X : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] l ≐ succ (pred l))
    (hc : Γ ⊢[PRAAx] gcd l q ≐ one) (ha : Γ ⊢[PRAAx] gcd a q ≐ one) :
    Γ ⊢[PRAAx] le X (q * l * cnt X q l a + q * l) :=
  (crt_count_bounds X hq hl hc ha).andE₂

/-- The summand of `C(X)` at `t` is `[t ≡ a (mod q)] [l ∣ t]`. -/
theorem cnt_pt {q l a : PTm n} (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] l ≐ succ (pred l)) (t : PTm n) :
    Γ ⊢[PRAAx] inst2 (gB fB) t (pairT (succ (pred (q * l))) (par q l a)) ≐
      eqb (rem t q) (rem a q) * eqb (rem t l) zero :=
  cls_pt (pos_of_one_le hq) hl (pos_mul (pos_of_one_le hq) hl).eqSymm t

end LeanProofs.IPRA.AnalyticNumberTheory.SieveCount
