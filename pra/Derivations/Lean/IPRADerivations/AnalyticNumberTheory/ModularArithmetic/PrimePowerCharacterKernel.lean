import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ConstructiveChineseRemainder

/-! # Kernel, principal-unit injectivity, and tower compatibility for `primePowerChar`

Extends `PrincipalUnitLog.lean` and `ConstructiveChineseRemainder.lean` with:

1. `principalBaseModulus p` (`4` for `p = 2`, `p` for odd `p`), divisibility of
   `primePowerModulus p t` into `primePowerModulus p s` for `t ≤ s`, and
   `primePowerGenerator_rem_base`.
2. Exported `principalSubgroupLog_spec` (via a local `expQuotBody` and
   `Foundations.BoundedInverse.bounded_preimage_spec`, without modifying
   `PrincipalUnitLog.lean`).
3. `primePowerChar_exp_principal`, `primePowerChar_inj_principal`, and
   `primePowerChar_eq_zero_iff_principal`.
4. Full tower compatibility `primePowerChar_tower_le`:
   `rem (primePowerChar p s u) (pw p t) ≐ primePowerChar p t u`
   for every prime `p`, every unit `u` coprime to `p`, and all `t ≤ s`,
   together with `primePowerChar_dvd_pow_iff`.

All proofs stay strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_pow_left coprime_pow_right)
open LeanProofs.IPRA.Foundations.BoundedInverse
  (boundedInjective boundedInto boundedPreimage boundedRange bounded_preimage_spec)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Base modulus and modulus-tower divisibility
-- ============================================================================

/-- Principal subgroup base modulus: `4` for `p = 2`, `p` for odd primes `p ≥ 3`. -/
def principalBaseModulus (p : PTm n) : PTm n :=
  sel (eqb p two) (two * two) p

@[simp] theorem subst_principalBaseModulus {m : ℕ} (σ : Fin n → PTm m) (p : PTm n) :
    Syn.subst σ (principalBaseModulus p) = principalBaseModulus (Syn.subst σ p) := by
  simp only [principalBaseModulus, sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    subst_eqb, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem principalBaseModulus_of_eq_two {p : PTm n} (h : Γ ⊢[PRAAx] p ≐ two) :
    Γ ⊢[PRAAx] principalBaseModulus p ≐ two * two :=
  sel_one (eqb_of_eq h)

theorem principalBaseModulus_of_ne_two {p : PTm n} (h : Γ ⊢[PRAAx] neg (p ≐ two)) :
    Γ ⊢[PRAAx] principalBaseModulus p ≐ p :=
  sel_zero (eqb_of_ne h)

theorem principalBaseModulus_two_le {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le two (principalBaseModulus p) := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · exact le_congr (.eqRefl two) (principalBaseModulus_of_eq_two Prf.hyp0).eqSymm (by ipra_le!)
  · exact le_congr (.eqRefl two) (principalBaseModulus_of_ne_two Prf.hyp0).eqSymm hp.andE₁.wk

theorem dvd_prime_primePowerModulus {p s : PTm n} :
    Γ ⊢[PRAAx] dvd p (primePowerModulus p s) := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · have hp2 : ((p ≐ two) :: Γ) ⊢[PRAAx] p ≐ two := Prf.hyp0
    have hmod := primePowerModulus_of_eq_two (s := s) hp2
    exact dvd_congr_left hp2.eqSymm
      (dvd_of_multiple (k := two * pw two s) (hmod.eqTrans (by ipra_ring)))
  · exact dvd_of_multiple (k := pw p s) (primePowerModulus_of_ne_two (s := s) Prf.hyp0)

theorem primePowerModulus_eq_base_mul_pow (p s : PTm n) :
    Γ ⊢[PRAAx] primePowerModulus p s ≐ principalBaseModulus p * pw p s := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · have hp2 : ((p ≐ two) :: Γ) ⊢[PRAAx] p ≐ two := Prf.hyp0
    exact (primePowerModulus_of_eq_two hp2).eqTrans
      (congrMul (principalBaseModulus_of_eq_two hp2).eqSymm (congrPw hp2.eqSymm (.eqRefl s)))
  · have hne : (neg (p ≐ two) :: Γ) ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    exact (primePowerModulus_of_ne_two hne).eqTrans
      (congrMul (principalBaseModulus_of_ne_two hne).eqSymm (.eqRefl (pw p s)))

theorem dvd_primePowerModulus_of_le {p t s : PTm n} (hle : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] dvd (primePowerModulus p t) (primePowerModulus p s) := by
  have hB := primePowerModulus_eq_base_mul_pow (Γ := Γ) p s
  have hBt := primePowerModulus_eq_base_mul_pow (Γ := Γ) p t
  have hpow : Γ ⊢[PRAAx] dvd (pw p t) (pw p s) := Common.pw_dvd_of_le p hle
  have hfac := factor_of_dvd hpow
  refine dvd_of_multiple (k := quo (pw p s) (pw p t)) ?_
  exact hB.eqTrans ((congrMul (.eqRefl _) hfac).eqTrans
    ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul hBt.eqSymm (.eqRefl _))))

theorem primePowerGenerator_rem_base {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (primePowerGenerator p) (principalBaseModulus p) ≐ one := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · have hp2 : ((p ≐ two) :: Γ) ⊢[PRAAx] p ≐ two := Prf.hyp0
    have h4 : ((p ≐ two) :: Γ) ⊢[PRAAx] le two (two * two : PTm n) := by ipra_le!
    exact (congrAp2 remF (primePowerGenerator_of_eq_two hp2) (principalBaseModulus_of_eq_two hp2)).eqTrans
      ((rem_of_eq (by ipra_ring : _ ⊢[PRAAx] (num 5 : PTm n) ≐ one + (two * two) * one)).eqTrans
        ((Division.rem_add_mul one (two * two) one).eqTrans (Euler.rem_small h4 h4)))
  · have hne : (neg (p ≐ two) :: Γ) ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    exact (congrAp2 remF (primePowerGenerator_of_ne_two hne) (principalBaseModulus_of_ne_two hne)).eqTrans
      ((rem_of_eq (by ipra_ring : _ ⊢[PRAAx] one + p ≐ one + p * one)).eqTrans
        ((Division.rem_add_mul one p one).eqTrans (Euler.rem_small hp.andE₁.wk hp.andE₁.wk)))

-- ============================================================================
-- Section 2: Exported `principalSubgroupLog_spec`
-- ============================================================================

private def expQuotBody : PTm 2 :=
  quo (rem (pw (sndT (sndT (var 1))) (var 0)) (fstT (var 1) * fstT (sndT (var 1)))) (fstT (var 1))

private theorem expQuotBody_at (B R g i : PTm n) :
    Γ ⊢[PRAAx] inst2 expQuotBody i (pairT B (pairT R g)) ≐
      quo (rem (pw g i) (B * R)) B := by
  simp only [expQuotBody, inst2, quo, rem, pw, subst_ap2, subst_fstT, subst_sndT,
    Syn.subst_var, PTm.subst_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : Γ ⊢[PRAAx] fstT (pairT B (pairT R g)) ≐ B := fst_pair B (pairT R g)
  have h2 : Γ ⊢[PRAAx] sndT (pairT B (pairT R g)) ≐ pairT R g := snd_pair B (pairT R g)
  have hR : Γ ⊢[PRAAx] fstT (sndT (pairT B (pairT R g))) ≐ R := (congrFst h2).eqTrans (fst_pair R g)
  have hg : Γ ⊢[PRAAx] sndT (sndT (pairT B (pairT R g))) ≐ g := (congrSnd h2).eqTrans (snd_pair R g)
  exact congrAp2 quoF (congrAp2 remF (congrAp2 powF (.eqRefl i) hg) (congrMul h1 hR)) h1

private theorem rem_pw_base_one {g B : PTm n} (hB : Γ ⊢[PRAAx] le two B)
    (hgB : Γ ⊢[PRAAx] rem g B ≐ one) (i : PTm n) :
    Γ ⊢[PRAAx] rem (pw g i) B ≐ one := by
  have h1B : Γ ⊢[PRAAx] rem one B ≐ one := Euler.rem_small hB hB
  let P : Fm PTm (n + 1) := rem (pw (Syn.shift g) (var 0)) (Syn.shift B) ≐ one
  ipra_qfind_at i with P [P, rem, pw, subst_ap2, PTm.subst_num]
  · exact (rem_of_eq (pw_zero g)).eqTrans h1B
  · let Δ := P :: Γ.map Fm.shift
    have hB' : Δ ⊢[PRAAx] le two (Syn.shift B) :=
      Prf.wk (by simpa only [Syn.shift, Fm.shift, subst_le, two, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.shift hB)
    have hgB' : Δ ⊢[PRAAx] rem (Syn.shift g) (Syn.shift B) ≐ one :=
      Prf.wk (by simpa only [Syn.shift, Fm.shift, Fm.subst_eq, rem, subst_ap2, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.shift hgB)
    have h1B' : Δ ⊢[PRAAx] rem one (Syn.shift B) ≐ one := Euler.rem_small hB' hB'
    have hmul : Δ ⊢[PRAAx]
        rem (pw (Syn.shift g) (var 0) * Syn.shift g) (Syn.shift B) ≐
        rem (one * one) (Syn.shift B) :=
      rem_mul_congr_both (Euler.N_pos hB') (Prf.hyp0.eqTrans h1B'.eqSymm) (hgB'.eqTrans h1B'.eqSymm)
    exact (rem_of_eq (pw_succ (Syn.shift g) (var 0))).eqTrans
      (hmul.eqTrans ((rem_of_eq (one_mul one)).eqTrans h1B'))

private theorem quo_rem_lt_of_mul {B R x : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] lt (quo (rem x (B * R)) B) R := by
  have hBR := Common.pos_of_one_le (Common.one_le_mul B R hB hR)
  have hlt : Γ ⊢[PRAAx] lt (rem x (B * R)) (B * R) := (div_mod_at (x := x) hBR).andE₂
  have hdm := (div_mod_at (x := rem x (B * R)) (Common.pos_of_one_le hB)).andE₁
  have hle : Γ ⊢[PRAAx] le (B * quo (rem x (B * R)) B) (rem x (B * R)) :=
    le_congr (.eqRefl _) hdm.eqSymm (le_add_right _ _)
  exact Order.lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hlt)

private theorem power_ne_of_lt {B R g a b : PTm n}
    (hB : Γ ⊢[PRAAx] le two B) (hR : Γ ⊢[PRAAx] le one R)
    (hcop : Γ ⊢[PRAAx] gcd g (B * R) ≐ one)
    (hord : Γ ⊢[PRAAx] ord g (B * R) ≐ R)
    (hab : Γ ⊢[PRAAx] lt a b) (hb : Γ ⊢[PRAAx] lt b R)
    (heq : Γ ⊢[PRAAx] rem (pw g a) (B * R) ≐ rem (pw g b) (B * R)) :
    Γ ⊢[PRAAx] Fm.bot := by
  let M := B * R
  let d := monus b a
  have hM2 : Γ ⊢[PRAAx] le two M :=
    le_congr (Common.mul_one_right two) (.eqRefl M) (Common.mul_le_mul hB hR)
  have hMpos := Euler.N_pos hM2
  have hd1 : Γ ⊢[PRAAx] le one d := by
    have h2 : Γ ⊢[PRAAx] b ≐ succ a + monus b (succ a) := eq_add_of_le hab
    have hs : Γ ⊢[PRAAx] b ≐ a + succ (monus b (succ a)) := h2.eqTrans (by ipra_ring)
    have h3 : Γ ⊢[PRAAx] d ≐ succ (monus b (succ a)) :=
      (congrMonus hs (.eqRefl a)).eqTrans (add_monus' (succ (monus b (succ a))) a)
    exact le_congr (.eqRefl one) h3.eqSymm (Common.one_le_succ _)
  have hdR : Γ ⊢[PRAAx] lt d R := lt_of_le_of_lt (Common.monus_le_self b a) hb
  have hsum : Γ ⊢[PRAAx] a + d ≐ b := (eq_add_of_le (le_of_lt hab)).eqSymm
  have hpow : Γ ⊢[PRAAx] pw g b ≐ pw g a * pw g d :=
    (congrPw (.eqRefl g) hsum.eqSymm).eqTrans (pw_add g a d)
  have hga_cop : Γ ⊢[PRAAx] gcd (pw g a) M ≐ one := coprime_pow_left hcop a
  have hinv := PowerResidue.inv_spec hM2 hga_cop
  let iv := PowerResidue.inv (pw g a) M
  have h1 : Γ ⊢[PRAAx] rem (iv * pw g a) M ≐ rem one M :=
    (rem_of_eq (mul_comm iv (pw g a))).eqTrans hinv
  have hrem_d : Γ ⊢[PRAAx] rem (pw g d) M ≐ rem one M := by
    have hm := rem_mul_congr_both hMpos (.eqRefl (rem iv M)) (heq.eqTrans (rem_of_eq hpow))
    have hR' : Γ ⊢[PRAAx] rem (iv * (pw g a * pw g d)) M ≐ rem (pw g d) M :=
      (rem_of_eq (mul_assoc iv (pw g a) (pw g d)).eqSymm).eqTrans
        ((rem_mul_congr_both hMpos h1 (.eqRefl (rem (pw g d) M))).eqTrans (rem_of_eq (one_mul _)))
    exact hR'.eqSymm.eqTrans (hm.eqSymm.eqTrans h1)
  have hle_Rd : Γ ⊢[PRAAx] le R d :=
    PrimePowerOrder.exponent_lower hMpos hcop hord hd1 hrem_d
  exact lt_irrefl R _ (lt_of_le_of_lt hle_Rd hdR)

private theorem power_unique {B R g i j : PTm n}
    (hB : Γ ⊢[PRAAx] le two B) (hR : Γ ⊢[PRAAx] le one R)
    (hcop : Γ ⊢[PRAAx] gcd g (B * R) ≐ one)
    (hord : Γ ⊢[PRAAx] ord g (B * R) ≐ R)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R)
    (heq : Γ ⊢[PRAAx] rem (pw g i) (B * R) ≐ rem (pw g j) (B * R)) :
    Γ ⊢[PRAAx] i ≐ j := by
  refine .orE (lt_or_le i j) ?_ ?_
  · exact .botE _ (power_ne_of_lt hB.wk hR.wk hcop.wk hord.wk Prf.hyp0 hj.wk heq.wk)
  · refine .orE (lt_or_le j i) ?_ ?_
    · exact .botE _ (power_ne_of_lt hB.wk.wk hR.wk.wk hcop.wk.wk hord.wk.wk
        Prf.hyp0 hi.wk.wk heq.wk.wk.eqSymm)
    · exact le_antisymm Prf.hyp0 Prf.hyp1

private theorem principal_pow_witness {B R g u : PTm n}
    (hB : Γ ⊢[PRAAx] le two B) (hR : Γ ⊢[PRAAx] le one R)
    (hgB : Γ ⊢[PRAAx] rem g B ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd g (B * R) ≐ one)
    (hord : Γ ⊢[PRAAx] ord g (B * R) ≐ R)
    (hu : Γ ⊢[PRAAx] rem u B ≐ one) :
    let idx := boundedPreimage expQuotBody R (pairT B (pairT R g)) (quo (rem u (B * R)) B)
    Γ ⊢[PRAAx] lt idx R ⋏ (rem (pw g idx) (B * R) ≐ rem u (B * R)) := by
  intro idx
  have hB1 : Γ ⊢[PRAAx] le one B := le_trans Common.one_le_two hB
  have hrange : Γ ⊢[PRAAx] boundedRange expQuotBody R (pairT B (pairT R g)) := by
    unfold boundedRange boundedInto
    ipra_enter [hi] with [hB1, hR] using [subst_inst2, subst_pairT, subst_lt]
    ipra_scope i sh Δ
    exact lt_congr (expQuotBody_at (sh B) (sh R) (sh g) i).eqSymm (.eqRefl (sh R))
      (quo_rem_lt_of_mul hB1 hR)
  have hinj : Γ ⊢[PRAAx] boundedInjective expQuotBody R (pairT B (pairT R g)) := by
    apply Prf.allI
    apply Prf.impI
    apply Prf.allI
    apply Prf.impI
    apply Prf.impI
    let Δ :=
      (inst2 expQuotBody (var 1) (Syn.shift (Syn.shift (pairT B (pairT R g)))) ≐
       inst2 expQuotBody (var 0) (Syn.shift (Syn.shift (pairT B (pairT R g))))) ::
      lt (var 0) (Syn.shift (Syn.shift R)) ::
      (lt (var 0) (Syn.shift R) :: Γ.map Fm.shift).map Fm.shift
    let B' := Syn.shift (Syn.shift B)
    let R' := Syn.shift (Syn.shift R)
    let g' := Syn.shift (Syn.shift g)
    let i' : PTm (n + 2) := var 1
    let j' : PTm (n + 2) := var 0
    have sh2 {φ : Fm PTm n} (h : Γ ⊢[PRAAx] φ) : Δ ⊢[PRAAx] φ.shift.shift := by
      have h1 : (lt (var 0) (Syn.shift R) :: Γ.map Fm.shift) ⊢[PRAAx] φ.shift :=
        Prf.wk (ψ := lt (var 0) (Syn.shift R)) (Prf.shift h)
      have h2 : (lt (var 0) (Syn.shift (Syn.shift R)) ::
          (lt (var 0) (Syn.shift R) :: Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx] φ.shift.shift :=
        Prf.wk (ψ := lt (var 0) (Syn.shift (Syn.shift R))) (Prf.shift h1)
      exact Prf.wk h2
    have hB' : Δ ⊢[PRAAx] le two B' := by
      simpa only [B', Syn.shift, Fm.shift, subst_le, two, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using sh2 hB
    have hR' : Δ ⊢[PRAAx] le one R' := by
      simpa only [R', Syn.shift, Fm.shift, subst_le, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using sh2 hR
    have hgB' : Δ ⊢[PRAAx] rem g' B' ≐ one := by
      simpa only [g', B', Syn.shift, Fm.shift, Fm.subst_eq, rem, subst_ap2, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using sh2 hgB
    have hcop' : Δ ⊢[PRAAx] gcd g' (B' * R') ≐ one := by
      simpa only [g', B', R', Syn.shift, Fm.shift, Fm.subst_eq, Gcd.subst_gcd, PTm.subst_mul, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using sh2 hcop
    have hord' : Δ ⊢[PRAAx] ord g' (B' * R') ≐ R' := by
      simpa only [g', B', R', Syn.shift, Fm.shift, Fm.subst_eq, ord, Order.mu, Search.mu,
        Totient.phi, subst_ap2, subst_pairT, PTm.subst_mul, ConciseIPRA.PTm.subst_succ] using sh2 hord
    have hi' : Δ ⊢[PRAAx] lt i' R' := by
      have hh : (lt (var 0) (Syn.shift R) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift R) := Prf.hyp0
      have hh1 := Prf.wk (ψ := lt (var 0) (Syn.shift (Syn.shift R))) (Prf.shift hh)
      have hh2 : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift R)).shift := Prf.wk hh1
      simpa only [i', R', Syn.shift, Fm.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using hh2
    have hj' : Δ ⊢[PRAAx] lt j' R' := Prf.hyp1
    have heq' : Δ ⊢[PRAAx]
        inst2 expQuotBody i' (pairT B' (pairT R' g')) ≐
        inst2 expQuotBody j' (pairT B' (pairT R' g')) := by
      have hh : Δ ⊢[PRAAx]
          inst2 expQuotBody (var 1) (Syn.shift (Syn.shift (pairT B (pairT R g)))) ≐
          inst2 expQuotBody (var 0) (Syn.shift (Syn.shift (pairT B (pairT R g)))) := Prf.hyp0
      simpa only [i', j', B', R', g', Syn.shift, subst_pairT] using hh
    have hq_eq : Δ ⊢[PRAAx] quo (rem (pw g' i') (B' * R')) B' ≐ quo (rem (pw g' j') (B' * R')) B' :=
      (expQuotBody_at B' R' g' i').eqSymm.eqTrans
        (heq'.eqTrans (expQuotBody_at B' R' g' j'))
    have hBpos := Euler.N_pos hB'
    have hdm1 := (div_mod_at (x := rem (pw g' i') (B' * R')) hBpos).andE₁
    have hdm2 := (div_mod_at (x := rem (pw g' j') (B' * R')) hBpos).andE₁
    have hmul_dvd : Δ ⊢[PRAAx] dvd B' (B' * R') := dvd_of_multiple (.eqRefl (B' * R'))
    have hr1 : Δ ⊢[PRAAx] rem (rem (pw g' i') (B' * R')) B' ≐ one :=
      (rem_rem_of_dvd hmul_dvd).eqTrans (rem_pw_base_one hB' hgB' i')
    have hr2 : Δ ⊢[PRAAx] rem (rem (pw g' j') (B' * R')) B' ≐ one :=
      (rem_rem_of_dvd hmul_dvd).eqTrans (rem_pw_base_one hB' hgB' j')
    have hpow_eq : Δ ⊢[PRAAx] rem (pw g' i') (B' * R') ≐ rem (pw g' j') (B' * R') :=
      hdm1.eqTrans ((congrAdd (congrMul (.eqRefl B') hq_eq) (hr1.eqTrans hr2.eqSymm)).eqTrans hdm2.eqSymm)
    exact power_unique hB' hR' hcop' hord' hi' hj' hpow_eq
  have hlt_v : Γ ⊢[PRAAx] lt (quo (rem u (B * R)) B) R := quo_rem_lt_of_mul hB1 hR
  have hpre := bounded_preimage_spec expQuotBody R (pairT B (pairT R g))
    (quo (rem u (B * R)) B) hrange hinj hlt_v
  have hq_idx : Γ ⊢[PRAAx] quo (rem (pw g idx) (B * R)) B ≐ quo (rem u (B * R)) B :=
    (expQuotBody_at B R g idx).eqSymm.eqTrans hpre.andE₂
  have hBpos := Euler.N_pos hB
  have hdm1 := (div_mod_at (x := rem (pw g idx) (B * R)) hBpos).andE₁
  have hdm2 := (div_mod_at (x := rem u (B * R)) hBpos).andE₁
  have hmul_dvd : Γ ⊢[PRAAx] dvd B (B * R) := dvd_of_multiple (.eqRefl (B * R))
  have hr1 : Γ ⊢[PRAAx] rem (rem (pw g idx) (B * R)) B ≐ one :=
    (rem_rem_of_dvd hmul_dvd).eqTrans (rem_pw_base_one hB hgB idx)
  have hr2 : Γ ⊢[PRAAx] rem (rem u (B * R)) B ≐ one :=
    (rem_rem_of_dvd hmul_dvd).eqTrans hu
  exact .andI hpre.andE₁
    (hdm1.eqTrans ((congrAdd (congrMul (.eqRefl B) hq_idx) (hr1.eqTrans hr2.eqSymm)).eqTrans hdm2.eqSymm))

/-- Exported specification of `principalSubgroupLog`: on every principal unit
`u ≡ 1 (mod B)`, `idx := principalSubgroupLog B R g u` satisfies `idx < R` and
`g^idx ≡ u (mod B * R)`. -/
theorem principalSubgroupLog_spec {B R g u : PTm n}
    (hB : Γ ⊢[PRAAx] le two B) (hR : Γ ⊢[PRAAx] le one R)
    (hgB : Γ ⊢[PRAAx] rem g B ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd g (B * R) ≐ one)
    (hord : Γ ⊢[PRAAx] ord g (B * R) ≐ R)
    (hu : Γ ⊢[PRAAx] rem u B ≐ one) :
    Γ ⊢[PRAAx] lt (principalSubgroupLog B R g u) R ⋏
      (rem (pw g (principalSubgroupLog B R g u)) (B * R) ≐ rem u (B * R)) := by
  have hw := principal_pow_witness hB hR hgB hcop hord hu
  let k := boundedPreimage expQuotBody R (pairT B (pairT R g)) (quo (rem u (B * R)) B)
  have hlog_eq : Γ ⊢[PRAAx] principalSubgroupLog B R g u ≐ k :=
    (principalSubgroupLog_congr_rem hw.andE₂.eqSymm).eqTrans
      ((principalSubgroupLog_pow_gen hB hR hgB hcop hord).eqTrans
        (Division.div_mod_of_lt (Common.pos_of_one_le hR) hw.andE₁).andE₂)
  exact .andI (lt_congr hlog_eq.eqSymm (.eqRefl R) hw.andE₁)
    ((rem_of_eq (congrPw (.eqRefl g) hlog_eq)).eqTrans hw.andE₂)

-- ============================================================================
-- Section 3: Principal-unit exponent recovery, injectivity, and kernel
-- ============================================================================

private theorem dyadic_gen_eq' :
    Γ ⊢[PRAAx] (num 5 : PTm n) ≐ DyadicGenerator.generator zero one := by
  unfold DyadicGenerator.generator DyadicGenerator.level
  ipra_rw [add_zero zero, pw_zero two]
  ipra_ring

private theorem dyadic_level_eq' (s : PTm n) :
    Γ ⊢[PRAAx] (two * two) * pw two s ≐ DyadicGenerator.level zero s := by
  unfold DyadicGenerator.level
  exact congrMul (.eqRefl (two * two)) (congrPw (.eqRefl two) (zero_add s).eqSymm)

private theorem dyadic_gen_coprime' (s : PTm n) :
    Γ ⊢[PRAAx] gcd (num 5) ((two * two) * pw two s) ≐ one :=
  (Gcd.congrGcd dyadic_gen_eq' (dyadic_level_eq' s)).eqTrans (DyadicGenerator.generator_coprime zero one s)

private theorem dyadic_gen_order' (s : PTm n) :
    Γ ⊢[PRAAx] ord (num 5) ((two * two) * pw two s) ≐ pw two s := by
  have hodd1 : Γ ⊢[PRAAx] rem one two ≐ one := Euler.rem_small (le_refl two) (le_refl two)
  ipra_rw [dyadic_gen_eq', dyadic_level_eq' s] using [ord]
  exact DyadicGenerator.order_at_level zero one s hodd1

private theorem dyadic_gen_rem_four' :
    Γ ⊢[PRAAx] rem (num 5) (two * two : PTm n) ≐ one :=
  (rem_of_eq (by ipra_ring : _ ⊢[PRAAx] (num 5 : PTm n) ≐ one + (two * two) * one)).eqTrans
    ((Division.rem_add_mul one (two * two) one).eqTrans (Euler.rem_small (by ipra_le!) (by ipra_le!)))

private theorem odd_rem_four_eq_one_or_three {u : PTm n}
    (hodd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] (rem u (two * two) ≐ one) ⋎ (rem u (two * two) ≐ num 3) := by
  let q := quo (rem u (two * two)) two
  have h4pos := Euler.N_pos (show Γ ⊢[PRAAx] le two (two * two : PTm n) by ipra_le!)
  have hlt4 : Γ ⊢[PRAAx] lt (rem u (two * two)) (two * two) := (div_mod_at (x := u) h4pos).andE₂
  have hrem2 : Γ ⊢[PRAAx] rem (rem u (two * two)) two ≐ one :=
    (rem_rem_of_dvd (dvd_of_multiple (.eqRefl (two * two)))).eqTrans hodd
  have hdm : Γ ⊢[PRAAx] rem u (two * two) ≐ two * q + one :=
    (div_mod_at (x := rem u (two * two)) Common.two_pos).andE₁.eqTrans (congrAdd (.eqRefl _) hrem2)
  have hqlt2 : Γ ⊢[PRAAx] lt q two := by
    have h1 : Γ ⊢[PRAAx] le (two * q) (rem u (two * two)) :=
      le_congr (.eqRefl _) hdm.eqSymm (le_add_right _ _)
    exact Order.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 hlt4)
  refine .orE (zero_or_succ q) ?_ ?_
  · have hq0 : ((q ≐ zero) :: Γ) ⊢[PRAAx] q ≐ zero := Prf.hyp0
    exact .orI₁ (hdm.wk.eqTrans (by ipra_lc 2 * natEq hq0))
  · have hq1 : ((q ≐ succ (pred q)) :: Γ) ⊢[PRAAx] q ≐ one :=
      le_antisymm (Order.le_of_lt_succ hqlt2.wk) (Common.one_le_of_pos Prf.hyp0)
    exact .orI₂ (hdm.wk.eqTrans (by ipra_lc 2 * natEq hq1))

private theorem dyadic_neg_one_rem_four (s : PTm n) :
    Γ ⊢[PRAAx] rem (monus ((two * two) * pw two s) one) (two * two) ≐ num 3 := by
  let M := (two * two) * pw two s
  have hR1 : Γ ⊢[PRAAx] le one (pw two s) := pw_one_le Common.one_le_two s
  have hM1 : Γ ⊢[PRAAx] le one M := Common.one_le_mul (two * two) (pw two s) (by ipra_le!) hR1
  have hsplit : Γ ⊢[PRAAx] M ≐ one + monus M one := eq_add_of_le hM1
  have hMfac : Γ ⊢[PRAAx] M ≐ one + (num 3 + (two * two) * pred (pw two s)) :=
    (congrMul (.eqRefl (two * two)) (Common.pos_of_one_le hR1)).eqTrans (by ipra_ring)
  have heq : Γ ⊢[PRAAx] one + monus M one ≐ one + (num 3 + (two * two) * pred (pw two s)) :=
    hsplit.eqSymm.eqTrans hMfac
  have hsub : Γ ⊢[PRAAx] monus M one ≐ num 3 + (two * two) * pred (pw two s) := by
    ipra_lc natEq heq
  exact (rem_of_eq hsub).eqTrans
    ((Division.rem_add_mul (num 3) (two * two) (pred (pw two s))).eqTrans
      (Division.div_mod_of_lt (Euler.N_pos (by ipra_le!)) (by ipra_le!)).andE₂)

/-- Exponent recovery on principal units: if `u ≡ 1 (mod principalBaseModulus p)`, then
`primePowerGenerator p ^ (primePowerChar p s u) ≡ u (mod primePowerModulus p s)`. -/
theorem primePowerChar_exp_principal {p s u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] rem u (principalBaseModulus p) ≐ one) :
    Γ ⊢[PRAAx] rem (pw (primePowerGenerator p) (primePowerChar p s u)) (primePowerModulus p s) ≐
      rem u (primePowerModulus p s) := by
  have hR1 : Γ ⊢[PRAAx] le one (pw p s) := pw_one_le (le_trans Common.one_le_two hp.andE₁) s
  have hRpos := Common.pos_of_one_le hR1
  refine .orE (eq_or_ne p two) ?_ ?_
  · let Δ := (p ≐ two) :: Γ
    have hp2 : Δ ⊢[PRAAx] p ≐ two := Prf.hyp0
    have hmod := primePowerModulus_of_eq_two (s := s) hp2
    have hgen := primePowerGenerator_of_eq_two hp2
    have hu4 : Δ ⊢[PRAAx] rem u (two * two) ≐ one :=
      (congrAp2 remF (.eqRefl u) (principalBaseModulus_of_eq_two hp2).eqSymm).eqTrans hu.wk
    have hflip : Δ ⊢[PRAAx] dyadicSignFlip s u ≐ u := by
      unfold dyadicSignFlip
      have hq : Δ ⊢[PRAAx] quo (rem u (two * two)) two ≐ zero :=
        (congrAp2 quoF hu4 (.eqRefl two)).eqTrans
          (Division.div_mod_of_lt Common.two_pos (by ipra_le!)).andE₁
      exact (congrMul (.eqRefl u) ((congrAp2 powF hq (.eqRefl _)).eqTrans (pw_zero _))).eqTrans
        (Common.mul_one_right u)
    have hspec := principalSubgroupLog_spec (by ipra_le!) (pw_one_le Common.one_le_two s)
      dyadic_gen_rem_four' (dyadic_gen_coprime' s) (dyadic_gen_order' s) hu4
    have hchar : Δ ⊢[PRAAx] primePowerChar p s u ≐
        principalSubgroupLog (two * two) (pw two s) (num 5) u := by
      refine (primePowerChar_of_eq_two hp2).eqTrans ?_
      unfold dyadicPowerChar
      exact (congrAp2 remF (principalSubgroupLog_congr_rem (rem_of_eq hflip)) (.eqRefl _)).eqTrans
        (Division.div_mod_of_lt (Common.pos_of_one_le (pw_one_le Common.one_le_two s)) hspec.andE₁).andE₂
    exact (congrAp2 remF (congrPw hgen hchar) hmod).eqTrans
      (hspec.andE₂.eqTrans (congrAp2 remF (.eqRefl u) hmod.eqSymm))
  · let Δ := neg (p ≐ two) :: Γ
    have hne : Δ ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    have h3 := OddPrimePowerGenerator.three_le_of_prime_ne_two hp.wk hne
    have hmod := primePowerModulus_of_ne_two (s := s) hne
    have hgen := primePowerGenerator_of_ne_two hne
    have hup : Δ ⊢[PRAAx] rem u p ≐ one :=
      (congrAp2 remF (.eqRefl u) (principalBaseModulus_of_ne_two hne).eqSymm).eqTrans hu.wk
    have h1p : Δ ⊢[PRAAx] rem (one + p) p ≐ one :=
      (rem_of_eq (by ipra_ring : _ ⊢[PRAAx] one + p ≐ one + p * one)).eqTrans
        ((Division.rem_add_mul one p one).eqTrans (Euler.rem_small hp.andE₁.wk hp.andE₁.wk))
    have hspec := principalSubgroupLog_spec hp.andE₁.wk hR1.wk h1p
      (OddPrimePowerGenerator.one_add_prime_coprime p s)
      (OddPrimePowerGenerator.one_add_prime_order p s hp.wk h3) hup
    let k := principalSubgroupLog p (pw p s) (one + p) u
    have hgc := primePowerChar_generator (Γ := Δ) (s := s) hp.wk
    have hchar : Δ ⊢[PRAAx] primePowerChar p s u ≐ k :=
      (primePowerChar_congr_rem
        ((congrAp2 remF (.eqRefl u) hmod).eqTrans
          (hspec.andE₂.eqSymm.eqTrans
            (congrAp2 remF (congrPw hgen.eqSymm (.eqRefl k)) hmod.eqSymm)))).eqTrans
        ((primePowerChar_pow k hp.wk hgc.andE₁).eqTrans
          ((Division.rem_mul_congr_all (.eqRefl (rem k (pw p s)))
              ((rem_of_eq hgc.andE₂).eqTrans (rem_rem_of_dvd (dvd_refl _)))).eqTrans
            ((rem_of_eq (Common.mul_one_right k)).eqTrans
              (Division.div_mod_of_lt hRpos.wk hspec.andE₁).andE₂)))
    exact (congrAp2 remF (congrPw hgen hchar) hmod).eqTrans
      (hspec.andE₂.eqTrans (congrAp2 remF (.eqRefl u) hmod.eqSymm))

/-- Injectivity of `primePowerChar p s` on principal units `u, v ≡ 1 (mod principalBaseModulus p)`. -/
theorem primePowerChar_inj_principal {p s u v : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] rem u (principalBaseModulus p) ≐ one)
    (hv : Γ ⊢[PRAAx] rem v (principalBaseModulus p) ≐ one) :
    (Γ ⊢[PRAAx] primePowerChar p s u ≐ primePowerChar p s v) ↔
      (Γ ⊢[PRAAx] rem u (primePowerModulus p s) ≐ rem v (primePowerModulus p s)) := by
  refine ⟨fun h => ?_, primePowerChar_congr_rem⟩
  have h1 := primePowerChar_exp_principal (s := s) hp hu
  have h2 := primePowerChar_exp_principal (s := s) hp hv
  exact h1.eqSymm.eqTrans ((rem_of_eq (congrPw (.eqRefl (primePowerGenerator p)) h)).eqTrans h2)

/-- Exact kernel characterization on principal units `u ≡ 1 (mod principalBaseModulus p)`. -/
theorem primePowerChar_eq_zero_iff_principal {p s u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] rem u (principalBaseModulus p) ≐ one) :
    (Γ ⊢[PRAAx] primePowerChar p s u ≐ zero) ↔
      (Γ ⊢[PRAAx] rem u (primePowerModulus p s) ≐ rem one (primePowerModulus p s)) := by
  have h1B : Γ ⊢[PRAAx] rem one (principalBaseModulus p) ≐ one :=
    Euler.rem_small (principalBaseModulus_two_le hp) (principalBaseModulus_two_le hp)
  have hiff := primePowerChar_inj_principal (s := s) hp hu h1B
  exact ⟨fun hz => hiff.mp (hz.eqTrans (primePowerChar_one hp).eqSymm),
    fun hr => (hiff.mpr hr).eqTrans (primePowerChar_one hp)⟩

-- ============================================================================
-- Section 4: Tower compatibility and divisibility characterization
-- ============================================================================

private theorem primePowerChar_tower_principal {p t s u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hle : Γ ⊢[PRAAx] le t s)
    (hu : Γ ⊢[PRAAx] rem u (principalBaseModulus p) ≐ one) :
    Γ ⊢[PRAAx] rem (primePowerChar p s u) (pw p t) ≐ primePowerChar p t u := by
  let c := primePowerChar p s u
  have hexp := primePowerChar_exp_principal (s := s) hp hu
  have hdvd := dvd_primePowerModulus_of_le (p := p) hle
  have hrem_t : Γ ⊢[PRAAx] rem u (primePowerModulus p t) ≐
      rem (pw (primePowerGenerator p) c) (primePowerModulus p t) :=
    (rem_rem_of_dvd hdvd).eqSymm.eqTrans
      ((congrAp2 remF hexp.eqSymm (.eqRefl _)).eqTrans (rem_rem_of_dvd hdvd))
  have hgc := primePowerChar_generator (s := t) hp
  exact ((primePowerChar_congr_rem hrem_t).eqTrans
    ((primePowerChar_pow c hp hgc.andE₁).eqTrans
      ((Division.rem_mul_congr_all (.eqRefl (rem c (pw p t)))
          ((rem_of_eq hgc.andE₂).eqTrans (rem_rem_of_dvd (dvd_refl _)))).eqTrans
        (rem_of_eq (Common.mul_one_right c))))).eqSymm

private theorem pred_prime_coprime_pow' {p : PTm n} (t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] gcd (pred p) (pw p t) ≐ one := by
  have hpos : Γ ⊢[PRAAx] le one (pred p) :=
    Common.le_of_lt_succ (le_congr (.eqRefl two) (prime_eq_succ_pred hp) hp.andE₁)
  have hlt : Γ ⊢[PRAAx] lt (pred p) p :=
    le_congr (.eqRefl (succ (pred p))) (prime_eq_succ_pred hp).eqSymm (le_refl _)
  have hndvd : Γ ⊢[PRAAx] neg (dvd p (pred p)) :=
    .impI (lt_irrefl p _ (lt_of_le_of_lt (dvd_le_of_pos Prf.hyp0 (Common.pos_of_one_le hpos.wk)) hlt.wk))
  exact coprime_pow_right (Gcd.coprime_symm (gcd_prime hp hndvd)) t

/-- Full tower compatibility of `primePowerChar` on all units coprime to `p`:
for every prime `p`, every `u` with `gcd p u = 1`, and all `t ≤ s`,
`rem (primePowerChar p s u) (pw p t) ≐ primePowerChar p t u`. -/
theorem primePowerChar_tower_le {p t s u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hle : Γ ⊢[PRAAx] le t s)
    (hu : Γ ⊢[PRAAx] gcd p u ≐ one) :
    Γ ⊢[PRAAx] rem (primePowerChar p s u) (pw p t) ≐ primePowerChar p t u := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · let Δ := (p ≐ two) :: Γ
    have hp2 : Δ ⊢[PRAAx] p ≐ two := Prf.hyp0
    have hu2 : Δ ⊢[PRAAx] gcd two u ≐ one :=
      (Gcd.congrGcd hp2.eqSymm (.eqRefl u)).eqTrans hu.wk
    have hodd : Δ ⊢[PRAAx] rem u two ≐ one :=
      DyadicGenerator.rem_two_of_not_dvd u (neg_dvd_of_prime_coprime PhiLower.prime_two hu2)
    refine .orE (odd_rem_four_eq_one_or_three hodd) ?_ ?_
    · have huB : ((rem u (two * two) ≐ one) :: Δ) ⊢[PRAAx] rem u (principalBaseModulus p) ≐ one :=
        (congrAp2 remF (.eqRefl u) (principalBaseModulus_of_eq_two hp2.wk)).eqTrans Prf.hyp0
      exact primePowerChar_tower_principal hp.wk.wk hle.wk.wk huB
    · let Δ' := (rem u (two * two) ≐ num 3) :: Δ
      let Ms := primePowerModulus p s
      let Mt := primePowerModulus p t
      let neg1 := monus Ms one
      let v := u * neg1
      have hMs : Δ' ⊢[PRAAx] Ms ≐ (two * two) * pw two s := primePowerModulus_of_eq_two hp2.wk
      have hneg4 : Δ' ⊢[PRAAx] rem neg1 (two * two) ≐ num 3 :=
        (rem_of_eq (congrMonus hMs (.eqRefl one))).eqTrans (dyadic_neg_one_rem_four s)
      have h4pos : Δ' ⊢[PRAAx] (two * two : PTm n) ≐ succ (pred (two * two)) :=
        Euler.N_pos (by ipra_le!)
      have h3s : Δ' ⊢[PRAAx] rem (num 3) (two * two) ≐ num 3 :=
        (Division.div_mod_of_lt h4pos (by ipra_le!)).andE₂
      have hv4 : Δ' ⊢[PRAAx] rem v (two * two) ≐ one :=
        (rem_mul_congr_both h4pos (Prf.hyp0.eqTrans h3s.eqSymm) (hneg4.eqTrans h3s.eqSymm)).eqTrans
          ((rem_of_eq (by ipra_ring : Δ' ⊢[PRAAx] num 3 * num 3 ≐ one + (two * two) * two)).eqTrans
            ((Division.rem_add_mul one (two * two) two).eqTrans (Euler.rem_small (by ipra_le!) (by ipra_le!))))
      have hvB : Δ' ⊢[PRAAx] rem v (principalBaseModulus p) ≐ one :=
        (congrAp2 remF (.eqRefl v) (principalBaseModulus_of_eq_two hp2.wk)).eqTrans hv4
      have hneg_cop_s : Δ' ⊢[PRAAx] gcd p neg1 ≐ one :=
        coprime_prime_of_coprime_primePowerModulus (s := s)
          (Gcd.coprime_symm (minus_one_unit Ms (Common.pos_of_one_le (primePowerModulus_one_le hp.wk.wk))))
      have hneg_s0 : Δ' ⊢[PRAAx] primePowerChar p s neg1 ≐ zero := primePowerChar_neg_one hp.wk.wk
      have hchar_vs : Δ' ⊢[PRAAx] primePowerChar p s v ≐ primePowerChar p s u :=
        (primePowerChar_mul_of_coprime_prime hp.wk.wk hu.wk.wk hneg_cop_s).eqTrans
          ((rem_of_eq ((congrAdd (.eqRefl _) hneg_s0).eqTrans (add_zero _))).eqTrans
            (Division.div_mod_of_lt
              (Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁.wk.wk) s))
              (primePowerChar_lt hp.wk.wk)).andE₂)
      have hneg_rem_t : Δ' ⊢[PRAAx] rem neg1 Mt ≐ rem (monus Mt one) Mt := by
        have hdvd := dvd_primePowerModulus_of_le (Γ := Δ') (p := p) hle.wk.wk
        have hMs1 := primePowerModulus_one_le (Γ := Δ') (s := s) hp.wk.wk
        have hMt1 := primePowerModulus_one_le (Γ := Δ') (s := t) hp.wk.wk
        have hadd_s : Δ' ⊢[PRAAx] neg1 + one ≐ Ms :=
          (add_comm neg1 one).eqTrans (eq_add_of_le hMs1).eqSymm
        have hadd_t : Δ' ⊢[PRAAx] monus Mt one + one ≐ Mt :=
          (add_comm (monus Mt one) one).eqTrans (eq_add_of_le hMt1).eqSymm
        have hsum_mod : Δ' ⊢[PRAAx] rem (neg1 + one) Mt ≐ rem (monus Mt one + one) Mt :=
          (rem_of_eq hadd_s).eqTrans
            (hdvd.eqTrans ((dvd_refl Mt).eqSymm.eqTrans (rem_of_eq hadd_t.eqSymm)))
        -- Cancel +1 modulo Mt using (neg1 + 1) + (Mt - 1) ≡ (Mt - 1) + 1 + neg1
        have hstep : Δ' ⊢[PRAAx] rem (neg1 + (one + monus Mt one)) Mt ≐
            rem (monus Mt one + (one + monus Mt one)) Mt :=
          (rem_of_eq (add_assoc neg1 one (monus Mt one)).eqSymm).eqTrans
            ((Division.rem_add_congr_all hsum_mod (.eqRefl _)).eqTrans
              (rem_of_eq (add_assoc (monus Mt one) one (monus Mt one))))
        have hzero : Δ' ⊢[PRAAx] rem (one + monus Mt one) Mt ≐ rem zero Mt :=
          (rem_of_eq (eq_add_of_le hMt1).eqSymm).eqTrans
            ((dvd_refl Mt).eqTrans (rem_zero Mt).eqSymm)
        exact ((rem_of_eq (add_zero neg1).eqSymm).eqTrans
          ((Division.rem_add_congr_all (.eqRefl _) hzero.eqSymm).eqTrans
            (hstep.eqTrans ((Division.rem_add_congr_all (.eqRefl _) hzero).eqTrans
              (rem_of_eq (add_zero (monus Mt one)))))))
      have hneg_t0 : Δ' ⊢[PRAAx] primePowerChar p t neg1 ≐ zero :=
        (primePowerChar_congr_rem hneg_rem_t).eqTrans (primePowerChar_neg_one hp.wk.wk)
      have hchar_vt : Δ' ⊢[PRAAx] primePowerChar p t v ≐ primePowerChar p t u :=
        (primePowerChar_mul_of_coprime_prime hp.wk.wk hu.wk.wk hneg_cop_s).eqTrans
          ((rem_of_eq ((congrAdd (.eqRefl _) hneg_t0).eqTrans (add_zero _))).eqTrans
            (Division.div_mod_of_lt
              (Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁.wk.wk) t))
              (primePowerChar_lt hp.wk.wk)).andE₂)
      exact (congrAp2 remF hchar_vs.eqSymm (.eqRefl (pw p t))).eqTrans
        ((primePowerChar_tower_principal hp.wk.wk hle.wk.wk hvB).eqTrans hchar_vt)
  · let Δ := neg (p ≐ two) :: Γ
    have hne : Δ ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    refine .orE (zero_or_succ t) ?_ ?_
    · have hRt1 : ((t ≐ zero) :: Δ) ⊢[PRAAx] pw p t ≐ one :=
        (congrPw (.eqRefl p) Prf.hyp0).eqTrans (pw_zero p)
      have hlt : ((t ≐ zero) :: Δ) ⊢[PRAAx] lt (primePowerChar p t u) one :=
        lt_congr (.eqRefl _) hRt1 (primePowerChar_lt hp.wk.wk)
      have hzR : ((t ≐ zero) :: Δ) ⊢[PRAAx] primePowerChar p t u ≐ zero :=
        le_antisymm (Common.le_of_lt_succ hlt) (zero_le _)
      have hzL : ((t ≐ zero) :: Δ) ⊢[PRAAx] rem (primePowerChar p s u) (pw p t) ≐ zero :=
        (congrAp2 remF (.eqRefl _) hRt1).eqTrans
          (le_antisymm (Common.le_of_lt_succ (div_mod_at (Common.succ_pos zero)).andE₂) (zero_le _))
      exact hzL.eqTrans hzR.eqSymm
    · let Δ' := (t ≐ succ (pred t)) :: Δ
      have hRt2 : Δ' ⊢[PRAAx] le two (pw p t) :=
        le_trans hp.andE₁.wk.wk (le_base_pw (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)))
      have hRtpos := Euler.N_pos hRt2
      have hRs_cop : Δ' ⊢[PRAAx] gcd (primePowerModulus p s) u ≐ one :=
        coprime_primePowerModulus_of_coprime_prime hu.wk.wk
      have hRt_cop : Δ' ⊢[PRAAx] gcd (primePowerModulus p t) u ≐ one :=
        coprime_primePowerModulus_of_coprime_prime hu.wk.wk
      let v := pw u (pred p)
      have hvp : Δ' ⊢[PRAAx] rem v p ≐ one :=
        (RSA.fermat_unit_at hp.wk.wk (neg_dvd_of_prime_coprime hp.wk.wk hu.wk.wk)).eqTrans
          (Euler.rem_small hp.andE₁.wk.wk hp.andE₁.wk.wk)
      have hvB : Δ' ⊢[PRAAx] rem v (principalBaseModulus p) ≐ one :=
        (congrAp2 remF (.eqRefl v) (principalBaseModulus_of_ne_two hne.wk)).eqTrans hvp
      have hvtow := primePowerChar_tower_principal (t := t) (s := s) hp.wk.wk hle.wk.wk hvB
      have hpow_s := primePowerChar_pow (p := p) (s := s) (u := u) (pred p) hp.wk.wk hRs_cop
      have hpow_t := primePowerChar_pow (p := p) (s := t) (u := u) (pred p) hp.wk.wk hRt_cop
      have hpow_dvd : Δ' ⊢[PRAAx] dvd (pw p t) (pw p s) := Common.pw_dvd_of_le p hle.wk.wk
      have hmul_eq : Δ' ⊢[PRAAx]
          rem (pred p * primePowerChar p s u) (pw p t) ≐
            rem (pred p * primePowerChar p t u) (pw p t) :=
        ((rem_rem_of_dvd hpow_dvd).eqSymm.eqTrans (rem_of_eq hpow_s.eqSymm)).eqTrans
          (hvtow.eqTrans hpow_t)
      let iv := PowerResidue.inv (pred p) (pw p t)
      have hinv : Δ' ⊢[PRAAx] rem (iv * pred p) (pw p t) ≐ rem one (pw p t) :=
        (rem_of_eq (mul_comm iv (pred p))).eqTrans
          (PowerResidue.inv_spec hRt2 (pred_prime_coprime_pow' t hp.wk.wk))
      have cancel : ∀ {a : PTm n},
          Δ' ⊢[PRAAx] rem (iv * (pred p * a)) (pw p t) ≐ rem a (pw p t) := fun {a} =>
        (rem_of_eq (mul_assoc iv (pred p) a).eqSymm).eqTrans
          ((rem_mul_congr_both hRtpos hinv (.eqRefl (rem a (pw p t)))).eqTrans
            (rem_of_eq (one_mul a)))
      have hres := cancel.eqSymm.eqTrans
        ((rem_mul_congr_both hRtpos (.eqRefl (rem iv (pw p t))) hmul_eq).eqTrans cancel)
      exact hres.eqTrans (Division.div_mod_of_lt hRtpos (primePowerChar_lt hp.wk.wk)).andE₂

/-- Divisibility characterization of `primePowerChar`: for `t ≤ s` and `gcd p u = 1`,
`p^t ∣ primePowerChar p s u ↔ primePowerChar p t u = 0`. -/
theorem primePowerChar_dvd_pow_iff {p t s u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hle : Γ ⊢[PRAAx] le t s)
    (hu : Γ ⊢[PRAAx] gcd p u ≐ one) :
    (Γ ⊢[PRAAx] dvd (pw p t) (primePowerChar p s u)) ↔
      (Γ ⊢[PRAAx] primePowerChar p t u ≐ zero) := by
  have ht := primePowerChar_tower_le hp hle hu
  exact ⟨fun h => ht.eqSymm.eqTrans h, fun h => ht.eqTrans h⟩

#print axioms subst_principalBaseModulus
#print axioms principalBaseModulus_of_eq_two
#print axioms principalBaseModulus_of_ne_two
#print axioms principalBaseModulus_two_le
#print axioms dvd_prime_primePowerModulus
#print axioms primePowerModulus_eq_base_mul_pow
#print axioms dvd_primePowerModulus_of_le
#print axioms primePowerGenerator_rem_base
#print axioms principalSubgroupLog_spec
#print axioms primePowerChar_exp_principal
#print axioms primePowerChar_inj_principal
#print axioms primePowerChar_eq_zero_iff_principal
#print axioms primePowerChar_tower_le
#print axioms primePowerChar_dvd_pow_iff

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
