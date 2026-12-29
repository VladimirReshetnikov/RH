import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddPrimePowerGenerator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicGenerator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerRecovery
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrincipalUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveLogAlgebra
import IPRADerivations.Foundations.BoundedInverse
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Prime-power principal-unit discrete logarithms and additive characters

Constructs a bounded discrete logarithm `principalSubgroupLog B R g u` on any
cyclic principal subgroup `⟨g⟩ ⊆ (ℤ / (B * R) ℤ)^×` of exact order `R` with
`g ≡ 1 (mod B)`, and specializes it to obtain a **unified additive character**
`primePowerChar p s` (with binary tag `primePowerCharTag p s : PTm 2`) of order
`p^s` on all units coprime to `p`:

- For odd primes `p ≥ 3`: modulus `primePowerModulus p s = p * p^s = p^(s+1)`,
  generator `1 + p` (`OddPrimePowerGenerator.one_add_prime_order`), projected
  onto the principal subgroup via `u ↦ u^(p-1)` and rescaled by `(p-1)^(-1) mod p^s`.
- For `p = 2`: modulus `primePowerModulus 2 s = 4 * 2^s = 2^(s+2)`, generator `5`
  (`DyadicGenerator.order_at_level`), projected onto `1 + 4ℤ / 2^(s+2)ℤ` via
  the sign flip `u ↦ u * (4 * 2^s - 1)^(quo (rem u 4) 2)`.

All proofs stay strictly outside `GRH/` with zero `GRH/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_mul_left coprime_mul_right coprime_one coprime_pow_left coprime_pow_right)
open LeanProofs.IPRA.Foundations.BoundedInverse
  (boundedInjective boundedInto boundedPreimage boundedRange bounded_preimage_spec
   subst_boundedInto subst_boundedPreimage)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Part 1: Generic principal-subgroup discrete logarithm
-- ============================================================================

private def principalQuotientBody : PTm 2 :=
  quo (rem (pw (sndT (sndT (var 1))) (var 0)) (fstT (var 1) * fstT (sndT (var 1)))) (fstT (var 1))

private theorem principalQuotientBody_at (B R g i : PTm n) :
    Γ ⊢[PRAAx] inst2 principalQuotientBody i (pairT B (pairT R g)) ≐
      quo (rem (pw g i) (B * R)) B := by
  simp only [principalQuotientBody, inst2, quo, rem, pw, subst_ap2, subst_fstT, subst_sndT,
    Syn.subst_var, PTm.subst_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : Γ ⊢[PRAAx] fstT (pairT B (pairT R g)) ≐ B := fst_pair B (pairT R g)
  have h2 : Γ ⊢[PRAAx] sndT (pairT B (pairT R g)) ≐ pairT R g := snd_pair B (pairT R g)
  have hR : Γ ⊢[PRAAx] fstT (sndT (pairT B (pairT R g))) ≐ R := (congrFst h2).eqTrans (fst_pair R g)
  have hg : Γ ⊢[PRAAx] sndT (sndT (pairT B (pairT R g))) ≐ g := (congrSnd h2).eqTrans (snd_pair R g)
  exact congrAp2 quoF (congrAp2 remF (congrAp2 powF (.eqRefl i) hg) (congrMul h1 hR)) h1

/-- Discrete logarithm of a principal unit `u ≡ 1 (mod B)` with respect to a
generator `g` of exact order `R` modulo `B * R`. -/
def principalSubgroupLog (B R g u : PTm n) : PTm n :=
  boundedPreimage principalQuotientBody R (pairT B (pairT R g)) (quo (rem u (B * R)) B)

@[simp] theorem subst_principalSubgroupLog {m : ℕ} (σ : Fin n → PTm m) (B R g u : PTm n) :
    Syn.subst σ (principalSubgroupLog B R g u) =
      principalSubgroupLog (Syn.subst σ B) (Syn.subst σ R) (Syn.subst σ g) (Syn.subst σ u) := by
  simp only [principalSubgroupLog, subst_boundedPreimage, quo, rem, subst_ap2, subst_pairT,
    PTm.subst_mul]

private theorem rem_pw_eq_one {g B : PTm n} (hB : Γ ⊢[PRAAx] le two B)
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

private theorem rem_rem_mul_base {B R x : PTm n} :
    Γ ⊢[PRAAx] rem (rem x (B * R)) B ≐ rem x B :=
  rem_rem_of_dvd (dvd_of_multiple (.eqRefl (B * R)))

private theorem quo_rem_lt_right {B R x : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] lt (quo (rem x (B * R)) B) R := by
  have hBR := Common.pos_of_one_le (Common.one_le_mul B R hB hR)
  have hlt : Γ ⊢[PRAAx] lt (rem x (B * R)) (B * R) := (div_mod_at (x := x) hBR).andE₂
  have hdm := (div_mod_at (x := rem x (B * R)) (Common.pos_of_one_le hB)).andE₁
  have hle : Γ ⊢[PRAAx] le (B * quo (rem x (B * R)) B) (rem x (B * R)) :=
    le_congr (.eqRefl _) hdm.eqSymm (le_add_right _ _)
  exact Order.lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hlt)

private theorem principalSubgroup_power_ne_of_lt {B R g a b : PTm n}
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

private theorem principalSubgroup_power_unique {B R g i j : PTm n}
    (hB : Γ ⊢[PRAAx] le two B) (hR : Γ ⊢[PRAAx] le one R)
    (hcop : Γ ⊢[PRAAx] gcd g (B * R) ≐ one)
    (hord : Γ ⊢[PRAAx] ord g (B * R) ≐ R)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R)
    (heq : Γ ⊢[PRAAx] rem (pw g i) (B * R) ≐ rem (pw g j) (B * R)) :
    Γ ⊢[PRAAx] i ≐ j := by
  refine .orE (lt_or_le i j) ?_ ?_
  · exact .botE _ (principalSubgroup_power_ne_of_lt hB.wk hR.wk hcop.wk hord.wk Prf.hyp0 hj.wk heq.wk)
  · refine .orE (lt_or_le j i) ?_ ?_
    · exact .botE _ (principalSubgroup_power_ne_of_lt hB.wk.wk hR.wk.wk hcop.wk.wk hord.wk.wk
        Prf.hyp0 hi.wk.wk heq.wk.wk.eqSymm)
    · exact le_antisymm Prf.hyp0 Prf.hyp1

private theorem principalSubgroupLog_spec_of {B R g u : PTm n}
    (hB : Γ ⊢[PRAAx] le two B) (hR : Γ ⊢[PRAAx] le one R)
    (hgB : Γ ⊢[PRAAx] rem g B ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd g (B * R) ≐ one)
    (hord : Γ ⊢[PRAAx] ord g (B * R) ≐ R)
    (hu : Γ ⊢[PRAAx] rem u B ≐ one) :
    Γ ⊢[PRAAx] lt (principalSubgroupLog B R g u) R ⋏
      (rem (pw g (principalSubgroupLog B R g u)) (B * R) ≐ rem u (B * R)) := by
  have hB1 : Γ ⊢[PRAAx] le one B := le_trans Common.one_le_two hB
  have hrange : Γ ⊢[PRAAx] boundedRange principalQuotientBody R (pairT B (pairT R g)) := by
    unfold boundedRange boundedInto
    ipra_enter [hi] with [hB1, hR] using [subst_inst2, subst_pairT, subst_lt]
    ipra_scope i sh Δ
    exact lt_congr (principalQuotientBody_at (sh B) (sh R) (sh g) i).eqSymm (.eqRefl (sh R))
      (quo_rem_lt_right hB1 hR)
  have hinj : Γ ⊢[PRAAx] boundedInjective principalQuotientBody R (pairT B (pairT R g)) := by
    apply Prf.allI
    apply Prf.impI
    apply Prf.allI
    apply Prf.impI
    apply Prf.impI
    let Δ :=
      (inst2 principalQuotientBody (var 1) (Syn.shift (Syn.shift (pairT B (pairT R g)))) ≐
       inst2 principalQuotientBody (var 0) (Syn.shift (Syn.shift (pairT B (pairT R g))))) ::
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
        inst2 principalQuotientBody i' (pairT B' (pairT R' g')) ≐
        inst2 principalQuotientBody j' (pairT B' (pairT R' g')) := by
      have hh : Δ ⊢[PRAAx]
          inst2 principalQuotientBody (var 1) (Syn.shift (Syn.shift (pairT B (pairT R g)))) ≐
          inst2 principalQuotientBody (var 0) (Syn.shift (Syn.shift (pairT B (pairT R g)))) := Prf.hyp0
      simpa only [i', j', B', R', g', Syn.shift, subst_pairT] using hh
    have hq_eq : Δ ⊢[PRAAx] quo (rem (pw g' i') (B' * R')) B' ≐ quo (rem (pw g' j') (B' * R')) B' :=
      (principalQuotientBody_at B' R' g' i').eqSymm.eqTrans
        (heq'.eqTrans (principalQuotientBody_at B' R' g' j'))
    have hBpos := Euler.N_pos hB'
    have hdm1 := (div_mod_at (x := rem (pw g' i') (B' * R')) hBpos).andE₁
    have hdm2 := (div_mod_at (x := rem (pw g' j') (B' * R')) hBpos).andE₁
    have hr1 : Δ ⊢[PRAAx] rem (rem (pw g' i') (B' * R')) B' ≐ one :=
      rem_rem_mul_base.eqTrans (rem_pw_eq_one hB' hgB' i')
    have hr2 : Δ ⊢[PRAAx] rem (rem (pw g' j') (B' * R')) B' ≐ one :=
      rem_rem_mul_base.eqTrans (rem_pw_eq_one hB' hgB' j')
    have hpow_eq : Δ ⊢[PRAAx] rem (pw g' i') (B' * R') ≐ rem (pw g' j') (B' * R') :=
      hdm1.eqTrans ((congrAdd (congrMul (.eqRefl B') hq_eq) (hr1.eqTrans hr2.eqSymm)).eqTrans hdm2.eqSymm)
    exact principalSubgroup_power_unique hB' hR' hcop' hord' hi' hj' hpow_eq
  have hlt_v : Γ ⊢[PRAAx] lt (quo (rem u (B * R)) B) R := quo_rem_lt_right hB1 hR
  have hpre := bounded_preimage_spec principalQuotientBody R (pairT B (pairT R g))
    (quo (rem u (B * R)) B) hrange hinj hlt_v
  let idx := principalSubgroupLog B R g u
  have hq_idx : Γ ⊢[PRAAx] quo (rem (pw g idx) (B * R)) B ≐ quo (rem u (B * R)) B :=
    (principalQuotientBody_at B R g idx).eqSymm.eqTrans hpre.andE₂
  have hBpos := Euler.N_pos hB
  have hdm1 := (div_mod_at (x := rem (pw g idx) (B * R)) hBpos).andE₁
  have hdm2 := (div_mod_at (x := rem u (B * R)) hBpos).andE₁
  have hr1 : Γ ⊢[PRAAx] rem (rem (pw g idx) (B * R)) B ≐ one :=
    rem_rem_mul_base.eqTrans (rem_pw_eq_one hB hgB idx)
  have hr2 : Γ ⊢[PRAAx] rem (rem u (B * R)) B ≐ one := rem_rem_mul_base.eqTrans hu
  exact .andI hpre.andE₁
    (hdm1.eqTrans ((congrAdd (congrMul (.eqRefl B) hq_idx) (hr1.eqTrans hr2.eqSymm)).eqTrans hdm2.eqSymm))

/-- `principalSubgroupLog` depends only on the residue class modulo `B * R`. -/
theorem principalSubgroupLog_congr_rem {B R g u v : PTm n}
    (h : Γ ⊢[PRAAx] rem u (B * R) ≐ rem v (B * R)) :
    Γ ⊢[PRAAx] principalSubgroupLog B R g u ≐ principalSubgroupLog B R g v := by
  unfold principalSubgroupLog
  ipra_rw [h] using [subst_boundedPreimage, quo, subst_ap2]

private theorem principalSubgroupLog_eq_of_pow {B R g u i : PTm n}
    (hB : Γ ⊢[PRAAx] le two B) (hR : Γ ⊢[PRAAx] le one R)
    (hgB : Γ ⊢[PRAAx] rem g B ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd g (B * R) ≐ one)
    (hord : Γ ⊢[PRAAx] ord g (B * R) ≐ R)
    (hu : Γ ⊢[PRAAx] rem u B ≐ one)
    (hi : Γ ⊢[PRAAx] lt i R)
    (hpow : Γ ⊢[PRAAx] rem (pw g i) (B * R) ≐ rem u (B * R)) :
    Γ ⊢[PRAAx] principalSubgroupLog B R g u ≐ i := by
  have hsp := principalSubgroupLog_spec_of hB hR hgB hcop hord hu
  exact principalSubgroup_power_unique hB hR hcop hord hsp.andE₁ hi (hsp.andE₂.eqTrans hpow.eqSymm)

/-- `principalSubgroupLog B R g (g^i) = rem i R`. -/
theorem principalSubgroupLog_pow_gen {B R g i : PTm n}
    (hB : Γ ⊢[PRAAx] le two B) (hR : Γ ⊢[PRAAx] le one R)
    (hgB : Γ ⊢[PRAAx] rem g B ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd g (B * R) ≐ one)
    (hord : Γ ⊢[PRAAx] ord g (B * R) ≐ R) :
    Γ ⊢[PRAAx] principalSubgroupLog B R g (pw g i) ≐ rem i R := by
  have hMpos := Common.pos_of_one_le (Common.one_le_mul B R (le_trans Common.one_le_two hB) hR)
  have hpowR : Γ ⊢[PRAAx] rem (pw g R) (B * R) ≐ rem one (B * R) :=
    (rem_of_eq (congrPw (.eqRefl g) hord.eqSymm)).eqTrans (Order.order_cong hcop hMpos)
  have hpow_q : Γ ⊢[PRAAx] rem (pw (pw g R) (quo i R)) (B * R) ≐ rem one (B * R) := by
    let Q : Fm PTm (n + 1) :=
      rem (pw (pw (Syn.shift g) (Syn.shift R)) (var 0)) (Syn.shift B * Syn.shift R) ≐
        rem one (Syn.shift B * Syn.shift R)
    ipra_qfind_at (quo i R) with Q [Q, rem, pw, subst_ap2, PTm.subst_mul, PTm.subst_num]
    · exact rem_of_eq (pw_zero _)
    · let Δ := Q :: Γ.map Fm.shift
      have hpR' : Δ ⊢[PRAAx]
          rem (pw (Syn.shift g) (Syn.shift R)) (Syn.shift B * Syn.shift R) ≐
            rem one (Syn.shift B * Syn.shift R) :=
        Prf.wk (by simpa only [Syn.shift, Fm.shift, Fm.subst_eq, rem, pw, subst_ap2, PTm.subst_mul,
          one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.shift hpowR)
      have hM' : Δ ⊢[PRAAx]
          Syn.shift B * Syn.shift R ≐ succ (pred (Syn.shift B * Syn.shift R)) :=
        Prf.wk (by simpa only [Syn.shift, Fm.shift, Fm.subst_eq, PTm.subst_mul, PTm.subst_pred,
          ConciseIPRA.PTm.subst_succ] using Prf.shift hMpos)
      exact (rem_of_eq (pw_succ _ _)).eqTrans
        ((rem_mul_congr_both hM' Prf.hyp0 hpR').eqTrans (rem_of_eq (one_mul one)))
  have hdm := div_mod_at (x := i) (Common.pos_of_one_le hR)
  have hsplit : Γ ⊢[PRAAx] pw g i ≐ pw (pw g R) (quo i R) * pw g (rem i R) :=
    (congrPw (.eqRefl g) hdm.andE₁).eqTrans
      ((pw_add g _ _).eqTrans (congrMul (pw_pow g R (quo i R)).eqSymm (.eqRefl _)))
  have hred : Γ ⊢[PRAAx] rem (pw g (rem i R)) (B * R) ≐ rem (pw g i) (B * R) :=
    ((rem_of_eq (one_mul _).eqSymm).eqTrans
      (rem_mul_congr_both hMpos hpow_q.eqSymm (.eqRefl _))).eqTrans (rem_of_eq hsplit.eqSymm)
  exact principalSubgroupLog_eq_of_pow hB hR hgB hcop hord (rem_pw_eq_one hB hgB i) hdm.andE₂ hred

/-- `principalSubgroupLog B R g 1 = 0`. -/
theorem principalSubgroupLog_one {B R g : PTm n}
    (hB : Γ ⊢[PRAAx] le two B) (hR : Γ ⊢[PRAAx] le one R)
    (hgB : Γ ⊢[PRAAx] rem g B ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd g (B * R) ≐ one)
    (hord : Γ ⊢[PRAAx] ord g (B * R) ≐ R) :
    Γ ⊢[PRAAx] principalSubgroupLog B R g one ≐ zero :=
  (principalSubgroupLog_congr_rem (rem_of_eq (pw_zero g).eqSymm)).eqTrans
    ((principalSubgroupLog_pow_gen hB hR hgB hcop hord).eqTrans (rem_zero R))

/-- `principalSubgroupLog B R g g = rem 1 R`. -/
theorem principalSubgroupLog_gen {B R g : PTm n}
    (hB : Γ ⊢[PRAAx] le two B) (hR : Γ ⊢[PRAAx] le one R)
    (hgB : Γ ⊢[PRAAx] rem g B ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd g (B * R) ≐ one)
    (hord : Γ ⊢[PRAAx] ord g (B * R) ≐ R) :
    Γ ⊢[PRAAx] principalSubgroupLog B R g g ≐ rem one R :=
  (principalSubgroupLog_congr_rem (rem_of_eq (pw_one g).eqSymm)).eqTrans
    (principalSubgroupLog_pow_gen hB hR hgB hcop hord)

/-- `principalSubgroupLog` maps products of principal units to sums modulo `R`. -/
theorem principalSubgroupLog_mul {B R g u v : PTm n}
    (hB : Γ ⊢[PRAAx] le two B) (hR : Γ ⊢[PRAAx] le one R)
    (hgB : Γ ⊢[PRAAx] rem g B ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd g (B * R) ≐ one)
    (hord : Γ ⊢[PRAAx] ord g (B * R) ≐ R)
    (hu : Γ ⊢[PRAAx] rem u B ≐ one) (hv : Γ ⊢[PRAAx] rem v B ≐ one) :
    Γ ⊢[PRAAx] principalSubgroupLog B R g (u * v) ≐
      rem (principalSubgroupLog B R g u + principalSubgroupLog B R g v) R := by
  have hsu := principalSubgroupLog_spec_of hB hR hgB hcop hord hu
  have hsv := principalSubgroupLog_spec_of hB hR hgB hcop hord hv
  have hMpos := Common.pos_of_one_le (Common.one_le_mul B R (le_trans Common.one_le_two hB) hR)
  have hmul_rem : Γ ⊢[PRAAx] rem (u * v) (B * R) ≐
      rem (pw g (principalSubgroupLog B R g u + principalSubgroupLog B R g v)) (B * R) :=
    (rem_mul_congr_both hMpos hsu.andE₂.eqSymm hsv.andE₂.eqSymm).eqTrans
      (rem_of_eq (pw_add g _ _).eqSymm)
  exact (principalSubgroupLog_congr_rem hmul_rem).eqTrans
    (principalSubgroupLog_pow_gen hB hR hgB hcop hord)

-- ============================================================================
-- Part 2: Unified prime-power additive character (odd p and p = 2)
-- ============================================================================

/-- Additive character of order `p^s` on units modulo `p^(s+1)` for odd primes `p ≥ 3`. -/
def oddPrimePowerChar (p s u : PTm n) : PTm n :=
  rem (PowerResidue.inv (pred p) (pw p s) *
    principalSubgroupLog p (pw p s) (one + p) (pw u (pred p))) (pw p s)

/-- Sign projection sending every odd residue `u` modulo `4 * 2^s` into `1 + 4ℤ / 2^(s+2)ℤ`. -/
def dyadicSignFlip (s u : PTm n) : PTm n :=
  u * pw (monus ((two * two) * pw two s) one) (quo (rem u (two * two)) two)

/-- Additive character of order `2^s` on odd units modulo `2^(s+2) = 4 * 2^s`. -/
def dyadicPowerChar (s u : PTm n) : PTm n :=
  rem (principalSubgroupLog (two * two) (pw two s) (num 5) (dyadicSignFlip s u)) (pw two s)

/-- Conductor modulus `primePowerModulus p s`: `4 * 2^s = 2^(s+2)` if `p = 2`,
and `p * p^s = p^(s+1)` for odd primes `p ≥ 3`. -/
def primePowerModulus (p s : PTm n) : PTm n :=
  sel (eqb p two) ((two * two) * pw two s) (p * pw p s)

/-- Multiplicative generator `primePowerGenerator p`: `5` if `p = 2`, `1 + p` otherwise. -/
def primePowerGenerator (p : PTm n) : PTm n :=
  sel (eqb p two) (num 5) (one + p)

/-- Unified additive character of order `p^s` on units coprime to `p`. -/
def primePowerChar (p s u : PTm n) : PTm n :=
  sel (eqb p two) (dyadicPowerChar s u) (oddPrimePowerChar p s u)

theorem primePowerModulus_of_eq_two {p s : PTm n} (h : Γ ⊢[PRAAx] p ≐ two) :
    Γ ⊢[PRAAx] primePowerModulus p s ≐ (two * two) * pw two s :=
  sel_one (eqb_of_eq h)

theorem primePowerModulus_of_ne_two {p s : PTm n} (h : Γ ⊢[PRAAx] neg (p ≐ two)) :
    Γ ⊢[PRAAx] primePowerModulus p s ≐ p * pw p s :=
  sel_zero (eqb_of_ne h)

theorem primePowerGenerator_of_eq_two {p : PTm n} (h : Γ ⊢[PRAAx] p ≐ two) :
    Γ ⊢[PRAAx] primePowerGenerator p ≐ num 5 :=
  sel_one (eqb_of_eq h)

theorem primePowerGenerator_of_ne_two {p : PTm n} (h : Γ ⊢[PRAAx] neg (p ≐ two)) :
    Γ ⊢[PRAAx] primePowerGenerator p ≐ one + p :=
  sel_zero (eqb_of_ne h)

theorem primePowerChar_of_eq_two {p s u : PTm n} (h : Γ ⊢[PRAAx] p ≐ two) :
    Γ ⊢[PRAAx] primePowerChar p s u ≐ dyadicPowerChar s u :=
  sel_one (eqb_of_eq h)

theorem primePowerChar_of_ne_two {p s u : PTm n} (h : Γ ⊢[PRAAx] neg (p ≐ two)) :
    Γ ⊢[PRAAx] primePowerChar p s u ≐ oddPrimePowerChar p s u :=
  sel_zero (eqb_of_ne h)

theorem subst_primePowerChar {m k : ℕ} (σ : Fin m → PTm k) (a b c : PTm m) :
    Syn.subst σ (primePowerChar a b c) =
      primePowerChar (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c) := by
  simp only [primePowerChar, sel, subst_eqb, dyadicPowerChar, oddPrimePowerChar,
    dyadicSignFlip, subst_principalSubgroupLog, PowerResidue.inv, PowerResidue.bS,
    PowerResidue.bT, PowerResidue.bC, Bezout.subst_cur, gcd, subst_ex2, quo, rem, pw,
    subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, PTm.subst_pred, PTm.subst_num,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- Binary tag `PTm 2` for `primePowerChar p s`, ignoring the auxiliary parameter `var 1`. -/
def primePowerCharTag (p s : PTm 1) : PTm 2 :=
  primePowerChar (inst1 p (var 1)) (inst1 s (var 1)) (var 0)

theorem primePowerCharTag_at (p s u : PTm 1) :
    inst2 (primePowerCharTag p s) u (var 0) = primePowerChar p s u := by
  simp only [primePowerCharTag, inst2, subst_primePowerChar, subst_inst1,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

private theorem four_le_dyadic_mod (s : PTm n) :
    Γ ⊢[PRAAx] le (two * two) ((two * two) * pw two s) :=
  le_congr (Common.mul_one_right (two * two)) (.eqRefl _)
    (mul_le_mul_left (two * two) (pw_one_le Common.one_le_two s))

private theorem two_le_four : Γ ⊢[PRAAx] le two (two * two : PTm n) := by ipra_le!

private theorem odd_rem_four_cases {u : PTm n} (hodd : Γ ⊢[PRAAx] rem u two ≐ one) :
    let q := quo (rem u (two * two)) two
    Γ ⊢[PRAAx] ((q ≐ zero) ⋏ (rem u (two * two) ≐ one)) ⋎
      ((q ≐ one) ⋏ (rem u (two * two) ≐ num 3)) := by
  intro q
  have h4pos : Γ ⊢[PRAAx] (two * two : PTm n) ≐ succ (pred (two * two)) :=
    Euler.N_pos two_le_four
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
    have hr1 : ((q ≐ zero) :: Γ) ⊢[PRAAx] rem u (two * two) ≐ one :=
      hdm.wk.eqTrans (by ipra_lc 2 * natEq hq0)
    exact .orI₁ (.andI hq0 hr1)
  · have hq1 : ((q ≐ succ (pred q)) :: Γ) ⊢[PRAAx] q ≐ one :=
      le_antisymm (Order.le_of_lt_succ hqlt2.wk) (Common.one_le_of_pos Prf.hyp0)
    have hr3 : ((q ≐ succ (pred q)) :: Γ) ⊢[PRAAx] rem u (two * two) ≐ num 3 :=
      hdm.wk.eqTrans (by ipra_lc 2 * natEq hq1)
    exact .orI₂ (.andI hq1 hr3)

private theorem rem_neg_one_sq {M : PTm n} (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] rem (monus M one * monus M one) M ≐ rem one M := by
  let a := monus M one
  let b := monus M two
  have hsplit : Γ ⊢[PRAAx] M ≐ one + a := eq_add_of_le (le_trans Common.one_le_two hM)
  have hsplit2 : Γ ⊢[PRAAx] M ≐ two + b := eq_add_of_le hM
  have hab : Γ ⊢[PRAAx] a ≐ one + b :=
    add_left_cancel (hsplit.eqSymm.eqTrans (hsplit2.eqTrans (by ipra_ring)))
  have heq : Γ ⊢[PRAAx] a * a ≐ one + M * b := by
    ipra_lc natEq hsplit - 𝔞 a * natEq hsplit + 𝔞 M * natEq hab
  exact (rem_of_eq heq).eqTrans (Division.rem_add_mul one M b)

private theorem dyadic_mod_neg_one_rem_four (s : PTm n) :
    Γ ⊢[PRAAx] rem (monus ((two * two) * pw two s) one) (two * two) ≐ num 3 := by
  let M := (two * two) * pw two s
  have hM : Γ ⊢[PRAAx] le (two * two) M := four_le_dyadic_mod s
  have hsplit : Γ ⊢[PRAAx] M ≐ one + monus M one :=
    eq_add_of_le (le_trans (le_trans Common.one_le_two two_le_four) hM)
  have h4pos := Euler.N_pos (two_le_four (Γ := Γ))
  have hlt3 : Γ ⊢[PRAAx] lt (num 3) (two * two : PTm n) := by ipra_le!
  have hp := pw_one_le (Γ := Γ) Common.one_le_two s
  have hMfac : Γ ⊢[PRAAx] M ≐ (two * two) + (two * two) * pred (pw two s) := by
    have hps := Common.pos_of_one_le hp
    have heq : Γ ⊢[PRAAx] M ≐ (two * two) * succ (pred (pw two s)) :=
      congrMul (.eqRefl (two * two)) hps
    exact heq.eqTrans (by ipra_ring)
  have hsub : Γ ⊢[PRAAx] monus M one ≐ num 3 + (two * two) * pred (pw two s) :=
    add_left_cancel (hsplit.eqSymm.eqTrans (hMfac.eqTrans (by ipra_ring)))
  exact (rem_of_eq hsub).eqTrans
    ((Division.rem_add_mul (num 3) (two * two) (pred (pw two s))).eqTrans
      (Division.div_mod_of_lt h4pos hlt3).andE₂)

private theorem dyadicSignFlip_rem_four (s u : PTm n)
    (hodd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] rem (dyadicSignFlip s u) (two * two) ≐ one := by
  let M := (two * two) * pw two s
  let q := quo (rem u (two * two)) two
  have h4pos := Euler.N_pos (two_le_four (Γ := Γ))
  refine .orE (odd_rem_four_cases hodd) ?_ ?_
  · let Δ := ((q ≐ zero) ⋏ (rem u (two * two) ≐ one)) :: Γ
    have hq0 : Δ ⊢[PRAAx] q ≐ zero := Prf.hyp0.andE₁
    have hr1 : Δ ⊢[PRAAx] rem u (two * two) ≐ one := Prf.hyp0.andE₂
    have heq : Δ ⊢[PRAAx] dyadicSignFlip s u ≐ u := by
      unfold dyadicSignFlip
      ipra_rw [hq0, pw_zero] using [pw]
      exact Common.mul_one_right u
    exact (rem_of_eq heq).eqTrans hr1
  · let Δ := ((q ≐ one) ⋏ (rem u (two * two) ≐ num 3)) :: Γ
    have hq1 : Δ ⊢[PRAAx] q ≐ one := Prf.hyp0.andE₁
    have hr3 : Δ ⊢[PRAAx] rem u (two * two) ≐ num 3 := Prf.hyp0.andE₂
    have heq : Δ ⊢[PRAAx] dyadicSignFlip s u ≐ u * monus M one := by
      unfold dyadicSignFlip
      ipra_rw [hq1, pw_one] using [pw]
    have h3s : Δ ⊢[PRAAx] rem (num 3) (two * two) ≐ num 3 :=
      (Division.div_mod_of_lt h4pos.wk (by ipra_le!)).andE₂
    have hm := rem_mul_congr_both h4pos.wk (hr3.eqTrans h3s.eqSymm)
      ((dyadic_mod_neg_one_rem_four (Γ := Δ) s).eqTrans h3s.eqSymm)
    exact (rem_of_eq heq).eqTrans (hm.eqTrans
      ((rem_of_eq (by ipra_ring : Δ ⊢[PRAAx] num 3 * num 3 ≐ one + (two * two) * two)).eqTrans
        ((Division.rem_add_mul one (two * two) two).eqTrans (Euler.rem_small two_le_four two_le_four))))

private theorem dyadicSignFlip_congr_rem {s u v : PTm n}
    (h : Γ ⊢[PRAAx] rem u ((two * two) * pw two s) ≐ rem v ((two * two) * pw two s)) :
    Γ ⊢[PRAAx] rem (dyadicSignFlip s u) ((two * two) * pw two s) ≐
      rem (dyadicSignFlip s v) ((two * two) * pw two s) := by
  let M := (two * two) * pw two s
  have hMpos := Euler.N_pos (le_trans two_le_four (four_le_dyadic_mod (Γ := Γ) s))
  have h4 : Γ ⊢[PRAAx] rem u (two * two) ≐ rem v (two * two) :=
    (rem_rem_of_dvd (dvd_of_multiple (.eqRefl M))).eqSymm.eqTrans
      ((congrAp2 remF h (.eqRefl (two * two))).eqTrans (rem_rem_of_dvd (dvd_of_multiple (.eqRefl M))))
  have hq : Γ ⊢[PRAAx] quo (rem u (two * two)) two ≐ quo (rem v (two * two)) two :=
    congrAp2 quoF h4 (.eqRefl two)
  have hpw : Γ ⊢[PRAAx] pw (monus M one) (quo (rem u (two * two)) two) ≐
      pw (monus M one) (quo (rem v (two * two)) two) :=
    congrPw (.eqRefl (monus M one)) hq
  exact rem_mul_congr_both hMpos h (rem_of_eq hpw)

private theorem dyadicSignFlip_mul {s u v : PTm n}
    (hu : Γ ⊢[PRAAx] rem u two ≐ one) (hv : Γ ⊢[PRAAx] rem v two ≐ one) :
    Γ ⊢[PRAAx] rem (dyadicSignFlip s (u * v)) ((two * two) * pw two s) ≐
      rem (dyadicSignFlip s u * dyadicSignFlip s v) ((two * two) * pw two s) := by
  let M := (two * two) * pw two s
  let qu := quo (rem u (two * two)) two
  let qv := quo (rem v (two * two)) two
  have hM2 : Γ ⊢[PRAAx] le two M := le_trans two_le_four (four_le_dyadic_mod s)
  have hMpos := Euler.N_pos hM2
  have h4pos := Euler.N_pos (two_le_four (Γ := Γ))
  have hneg_sq := rem_neg_one_sq hM2
  have hq_of_rem : ∀ {Δ : List (Fm PTm n)} {w : PTm n},
      (Δ ⊢[PRAAx] rem w (two * two) ≐ one) →
      (Δ ⊢[PRAAx] quo (rem w (two * two)) two ≐ zero) := fun hw =>
    (congrAp2 quoF hw (.eqRefl two)).eqTrans (Division.div_mod_of_lt Common.two_pos (by ipra_le!)).andE₁
  have hq_of_rem3 : ∀ {Δ : List (Fm PTm n)} {w : PTm n},
      (Δ ⊢[PRAAx] rem w (two * two) ≐ num 3) →
      (Δ ⊢[PRAAx] quo (rem w (two * two)) two ≐ one) := fun hw =>
    (congrAp2 quoF hw (.eqRefl two)).eqTrans
      (div_mod_unique_at Common.two_pos (by ipra_ring : _ ⊢[PRAAx] num 3 ≐ two * one + one) (by ipra_le!)).andE₁
  refine .orE (odd_rem_four_cases hu) ?_ ?_
  · let Δ1 := ((qu ≐ zero) ⋏ (rem u (two * two) ≐ one)) :: Γ
    have hqu : Δ1 ⊢[PRAAx] qu ≐ zero := Prf.hyp0.andE₁
    have hru : Δ1 ⊢[PRAAx] rem u (two * two) ≐ one := Prf.hyp0.andE₂
    refine .orE (odd_rem_four_cases hv.wk) ?_ ?_
    · let Δ := ((qv ≐ zero) ⋏ (rem v (two * two) ≐ one)) :: Δ1
      have hqv : Δ ⊢[PRAAx] qv ≐ zero := Prf.hyp0.andE₁
      have hrv : Δ ⊢[PRAAx] rem v (two * two) ≐ one := Prf.hyp0.andE₂
      have h1s : Δ ⊢[PRAAx] rem one (two * two) ≐ one := Euler.rem_small two_le_four two_le_four
      have hruv : Δ ⊢[PRAAx] rem (u * v) (two * two) ≐ one :=
        (rem_mul_congr_both h4pos.wk.wk (hru.wk.eqTrans h1s.eqSymm) (hrv.eqTrans h1s.eqSymm)).eqTrans
          ((rem_of_eq (one_mul one)).eqTrans h1s)
      have hquv := hq_of_rem hruv
      unfold dyadicSignFlip
      exact rem_of_eq (by ipra_rw [hqu.wk, hqv, hquv, pw_zero] using [pw]; ipra_ring)
    · let Δ := ((qv ≐ one) ⋏ (rem v (two * two) ≐ num 3)) :: Δ1
      have hqv : Δ ⊢[PRAAx] qv ≐ one := Prf.hyp0.andE₁
      have hrv : Δ ⊢[PRAAx] rem v (two * two) ≐ num 3 := Prf.hyp0.andE₂
      have h1s : Δ ⊢[PRAAx] rem one (two * two) ≐ one := Euler.rem_small two_le_four two_le_four
      have h3s : Δ ⊢[PRAAx] rem (num 3) (two * two) ≐ num 3 :=
        (Division.div_mod_of_lt h4pos.wk.wk (by ipra_le!)).andE₂
      have hruv : Δ ⊢[PRAAx] rem (u * v) (two * two) ≐ num 3 :=
        (rem_mul_congr_both h4pos.wk.wk (hru.wk.eqTrans h1s.eqSymm) (hrv.eqTrans h3s.eqSymm)).eqTrans
          ((rem_of_eq (one_mul (num 3))).eqTrans h3s)
      have hquv := hq_of_rem3 hruv
      unfold dyadicSignFlip
      exact rem_of_eq (by ipra_rw [hqu.wk, hqv, hquv, pw_zero, pw_one] using [pw]; ipra_ring)
  · let Δ1 := ((qu ≐ one) ⋏ (rem u (two * two) ≐ num 3)) :: Γ
    have hqu : Δ1 ⊢[PRAAx] qu ≐ one := Prf.hyp0.andE₁
    have hru : Δ1 ⊢[PRAAx] rem u (two * two) ≐ num 3 := Prf.hyp0.andE₂
    refine .orE (odd_rem_four_cases hv.wk) ?_ ?_
    · let Δ := ((qv ≐ zero) ⋏ (rem v (two * two) ≐ one)) :: Δ1
      have hqv : Δ ⊢[PRAAx] qv ≐ zero := Prf.hyp0.andE₁
      have hrv : Δ ⊢[PRAAx] rem v (two * two) ≐ one := Prf.hyp0.andE₂
      have h1s : Δ ⊢[PRAAx] rem one (two * two) ≐ one := Euler.rem_small two_le_four two_le_four
      have h3s : Δ ⊢[PRAAx] rem (num 3) (two * two) ≐ num 3 :=
        (Division.div_mod_of_lt h4pos.wk.wk (by ipra_le!)).andE₂
      have hruv : Δ ⊢[PRAAx] rem (u * v) (two * two) ≐ num 3 :=
        (rem_mul_congr_both h4pos.wk.wk (hru.wk.eqTrans h3s.eqSymm) (hrv.eqTrans h1s.eqSymm)).eqTrans
          ((rem_of_eq (Common.mul_one_right (num 3))).eqTrans h3s)
      have hquv := hq_of_rem3 hruv
      unfold dyadicSignFlip
      exact rem_of_eq (by ipra_rw [hqu.wk, hqv, hquv, pw_zero, pw_one] using [pw]; ipra_ring)
    · let Δ := ((qv ≐ one) ⋏ (rem v (two * two) ≐ num 3)) :: Δ1
      have hqv : Δ ⊢[PRAAx] qv ≐ one := Prf.hyp0.andE₁
      have hrv : Δ ⊢[PRAAx] rem v (two * two) ≐ num 3 := Prf.hyp0.andE₂
      have h3s : Δ ⊢[PRAAx] rem (num 3) (two * two) ≐ num 3 :=
        (Division.div_mod_of_lt h4pos.wk.wk (by ipra_le!)).andE₂
      have hruv : Δ ⊢[PRAAx] rem (u * v) (two * two) ≐ one :=
        (rem_mul_congr_both h4pos.wk.wk (hru.wk.eqTrans h3s.eqSymm) (hrv.eqTrans h3s.eqSymm)).eqTrans
          ((rem_of_eq (by ipra_ring : Δ ⊢[PRAAx] num 3 * num 3 ≐ one + (two * two) * two)).eqTrans
            ((Division.rem_add_mul one (two * two) two).eqTrans (Euler.rem_small two_le_four two_le_four)))
      have hquv := hq_of_rem hruv
      unfold dyadicSignFlip
      have hL : Δ ⊢[PRAAx] rem (u * v * pw (monus M one) (quo (rem (u * v) (two * two)) two)) M ≐
          rem ((u * v) * one) M :=
        rem_of_eq (by ipra_rw [hquv, pw_zero] using [pw])
      have hR : Δ ⊢[PRAAx] rem ((u * pw (monus M one) qu) * (v * pw (monus M one) qv)) M ≐
          rem ((u * v) * (monus M one * monus M one)) M :=
        rem_of_eq (by ipra_rw [hqu.wk, hqv, pw_one] using [pw]; ipra_ring)
      exact hL.eqTrans ((rem_mul_congr_both hMpos.wk.wk (.eqRefl (rem (u * v) M)) hneg_sq.wk.wk.eqSymm).eqTrans hR.eqSymm)

private theorem dyadic_gen_eq :
    Γ ⊢[PRAAx] (num 5 : PTm n) ≐ DyadicGenerator.generator zero one := by
  unfold DyadicGenerator.generator DyadicGenerator.level
  ipra_rw [add_zero zero, pw_zero two]
  ipra_ring

private theorem dyadic_level_eq (s : PTm n) :
    Γ ⊢[PRAAx] (two * two) * pw two s ≐ DyadicGenerator.level zero s := by
  unfold DyadicGenerator.level
  exact congrMul (.eqRefl (two * two)) (congrPw (.eqRefl two) (zero_add s).eqSymm)

private theorem dyadic_gen_coprime (s : PTm n) :
    Γ ⊢[PRAAx] gcd (num 5) ((two * two) * pw two s) ≐ one :=
  (Gcd.congrGcd dyadic_gen_eq (dyadic_level_eq s)).eqTrans (DyadicGenerator.generator_coprime zero one s)

private theorem dyadic_gen_order (s : PTm n) :
    Γ ⊢[PRAAx] ord (num 5) ((two * two) * pw two s) ≐ pw two s := by
  have hodd1 : Γ ⊢[PRAAx] rem one two ≐ one := Euler.rem_small (le_refl two) (le_refl two)
  ipra_rw [dyadic_gen_eq, dyadic_level_eq s] using [ord]
  exact DyadicGenerator.order_at_level zero one s hodd1

private theorem dyadic_gen_rem_four :
    Γ ⊢[PRAAx] rem (num 5) (two * two : PTm n) ≐ one :=
  (rem_of_eq (by ipra_ring : _ ⊢[PRAAx] (num 5 : PTm n) ≐ one + (two * two) * one)).eqTrans
    ((Division.rem_add_mul one (two * two) one).eqTrans (Euler.rem_small two_le_four two_le_four))

private theorem odd_of_coprime_dyadic {s u : PTm n}
    (hu : Γ ⊢[PRAAx] gcd ((two * two) * pw two s) u ≐ one) :
    Γ ⊢[PRAAx] rem u two ≐ one := by
  have h2 : Γ ⊢[PRAAx] gcd two u ≐ one :=
    Gcd.coprime_divisors hu (dvd_of_multiple (by ipra_ring : _ ⊢[PRAAx] (two * two) * pw two s ≐ two * (two * pw two s))) (dvd_refl u)
  exact DyadicGenerator.rem_two_of_not_dvd u (neg_dvd_of_prime_coprime PhiLower.prime_two h2)

private theorem pred_prime_coprime_pow {p : PTm n} (s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] gcd (pred p) (pw p s) ≐ one := by
  have hpos : Γ ⊢[PRAAx] le one (pred p) :=
    Common.le_of_lt_succ (le_congr (.eqRefl two) (prime_eq_succ_pred hp) hp.andE₁)
  have hlt : Γ ⊢[PRAAx] lt (pred p) p :=
    le_congr (.eqRefl (succ (pred p))) (prime_eq_succ_pred hp).eqSymm (le_refl _)
  have hndvd : Γ ⊢[PRAAx] neg (dvd p (pred p)) :=
    .impI (lt_irrefl p _ (lt_of_le_of_lt (dvd_le_of_pos Prf.hyp0 (Common.pos_of_one_le hpos.wk)) hlt.wk))
  exact coprime_pow_right (Gcd.coprime_symm (gcd_prime hp hndvd)) s

private theorem fermat_pred_rem_one {p u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hu : Γ ⊢[PRAAx] gcd p u ≐ one) :
    Γ ⊢[PRAAx] rem (pw u (pred p)) p ≐ one :=
  (RSA.fermat_unit_at hp (neg_dvd_of_prime_coprime hp hu)).eqTrans (Euler.rem_small hp.andE₁ hp.andE₁)

/-- `primePowerModulus p s ≥ 1` for every prime `p`. -/
theorem primePowerModulus_one_le {p s : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (primePowerModulus p s) := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · have hp2 : ((p ≐ two) :: Γ) ⊢[PRAAx] p ≐ two := Prf.hyp0
    exact le_congr (.eqRefl one) (primePowerModulus_of_eq_two hp2).eqSymm
      (le_trans Common.one_le_two (le_trans two_le_four (four_le_dyadic_mod s)))
  · have hne : (neg (p ≐ two) :: Γ) ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    have hge : (neg (p ≐ two) :: Γ) ⊢[PRAAx] le p (p * pw p s) :=
      le_congr (Common.mul_one_right p) (.eqRefl _)
        (mul_le_mul_left p (pw_one_le (le_trans Common.one_le_two hp.andE₁.wk) s))
    exact le_congr (.eqRefl one) (primePowerModulus_of_ne_two hne).eqSymm
      (le_trans (le_trans Common.one_le_two hp.andE₁.wk) hge)

/-- `primePowerModulus p s ≥ 2` for every prime `p`. -/
theorem primePowerModulus_two_le {p s : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le two (primePowerModulus p s) := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · have hp2 : ((p ≐ two) :: Γ) ⊢[PRAAx] p ≐ two := Prf.hyp0
    exact le_congr (.eqRefl two) (primePowerModulus_of_eq_two hp2).eqSymm
      (le_trans two_le_four (four_le_dyadic_mod s))
  · have hne : (neg (p ≐ two) :: Γ) ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    have hge : (neg (p ≐ two) :: Γ) ⊢[PRAAx] le p (p * pw p s) :=
      le_congr (Common.mul_one_right p) (.eqRefl _)
        (mul_le_mul_left p (pw_one_le (le_trans Common.one_le_two hp.andE₁.wk) s))
    exact le_congr (.eqRefl two) (primePowerModulus_of_ne_two hne).eqSymm (le_trans hp.andE₁.wk hge)

/-- For `p = 2`, `primePowerModulus 2 s = 2^(s+2)`. -/
theorem primePowerModulus_eq_pow_two (s : PTm n) :
    Γ ⊢[PRAAx] primePowerModulus two s ≐ pw two (succ (succ s)) :=
  (primePowerModulus_of_eq_two (.eqRefl two)).eqTrans
    ((dyadic_level_eq s).eqTrans ((DyadicGenerator.level_power zero s).eqTrans
      (congrPw (.eqRefl two) (congrSucc (congrSucc (zero_add s))))))

/-- For odd `p`, `primePowerModulus p s = p^(s+1)`. -/
theorem primePowerModulus_eq_pow_odd {p s : PTm n} (hne : Γ ⊢[PRAAx] neg (p ≐ two)) :
    Γ ⊢[PRAAx] primePowerModulus p s ≐ pw p (succ s) :=
  (primePowerModulus_of_ne_two hne).eqTrans (OddPrimePowerGenerator.level_power p s)

/-- Coprimality with `p` implies coprimality with `primePowerModulus p s`. -/
theorem coprime_primePowerModulus_of_coprime_prime {p s u : PTm n}
    (hu : Γ ⊢[PRAAx] gcd p u ≐ one) :
    Γ ⊢[PRAAx] gcd (primePowerModulus p s) u ≐ one := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · have hp2 : ((p ≐ two) :: Γ) ⊢[PRAAx] p ≐ two := Prf.hyp0
    have hmod : ((p ≐ two) :: Γ) ⊢[PRAAx] primePowerModulus p s ≐ pw two (succ (succ s)) :=
      (primePowerModulus_of_eq_two hp2).eqTrans
        ((dyadic_level_eq s).eqTrans ((DyadicGenerator.level_power zero s).eqTrans
          (congrPw (.eqRefl two) (congrSucc (congrSucc (zero_add s))))))
    have h2 : ((p ≐ two) :: Γ) ⊢[PRAAx] gcd two u ≐ one :=
      (Gcd.congrGcd hp2.eqSymm (.eqRefl u)).eqTrans hu.wk
    exact (Gcd.congrGcd hmod (.eqRefl u)).eqTrans (coprime_pow_left h2 (succ (succ s)))
  · exact (Gcd.congrGcd (primePowerModulus_eq_pow_odd Prf.hyp0) (.eqRefl u)).eqTrans
      (coprime_pow_left hu.wk (succ s))

/-- Coprimality with `primePowerModulus p s` implies coprimality with `p`. -/
theorem coprime_prime_of_coprime_primePowerModulus {p s u : PTm n}
    (hu : Γ ⊢[PRAAx] gcd (primePowerModulus p s) u ≐ one) :
    Γ ⊢[PRAAx] gcd p u ≐ one := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · have hp2 : ((p ≐ two) :: Γ) ⊢[PRAAx] p ≐ two := Prf.hyp0
    have hmod : ((p ≐ two) :: Γ) ⊢[PRAAx] primePowerModulus p s ≐ pw two (succ (succ s)) :=
      (primePowerModulus_of_eq_two hp2).eqTrans
        ((dyadic_level_eq s).eqTrans ((DyadicGenerator.level_power zero s).eqTrans
          (congrPw (.eqRefl two) (congrSucc (congrSucc (zero_add s))))))
    have h2 : ((p ≐ two) :: Γ) ⊢[PRAAx] gcd two u ≐ one :=
      Gcd.coprime_divisors ((Gcd.congrGcd hmod.eqSymm (.eqRefl u)).eqTrans hu.wk)
        (dvd_of_multiple ((pw_succ two (succ s)).eqTrans (mul_comm _ _))) (dvd_refl u)
    exact (Gcd.congrGcd hp2 (.eqRefl u)).eqTrans h2
  · have hne : (neg (p ≐ two) :: Γ) ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    have hmod := primePowerModulus_eq_pow_odd (s := s) hne
    exact Gcd.coprime_divisors ((Gcd.congrGcd hmod.eqSymm (.eqRefl u)).eqTrans hu.wk)
      (dvd_of_multiple ((pw_succ p s).eqTrans (mul_comm _ _))) (dvd_refl u)

/-- `primePowerChar p s u < p^s` for every prime `p`. -/
theorem primePowerChar_lt {p s u : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (primePowerChar p s u) (pw p s) := by
  have hR : Γ ⊢[PRAAx] le one (pw p s) := pw_one_le (le_trans Common.one_le_two hp.andE₁) s
  refine .orE (eq_or_ne p two) ?_ ?_
  · have hp2 : ((p ≐ two) :: Γ) ⊢[PRAAx] p ≐ two := Prf.hyp0
    have hpos2 : ((p ≐ two) :: Γ) ⊢[PRAAx] le one (pw two s) := pw_one_le Common.one_le_two s
    have hlt := (div_mod_at (x := principalSubgroupLog (two * two) (pw two s) (num 5) (dyadicSignFlip s u))
      (Common.pos_of_one_le hpos2)).andE₂
    exact lt_congr (primePowerChar_of_eq_two hp2).eqSymm (congrPw hp2.eqSymm (.eqRefl s)) hlt
  · have hne : (neg (p ≐ two) :: Γ) ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    exact lt_congr (primePowerChar_of_ne_two hne).eqSymm (.eqRefl _)
      ((div_mod_at (Common.pos_of_one_le hR.wk)).andE₂)

/-- `primePowerChar p s` depends only on the residue class modulo `primePowerModulus p s`. -/
theorem primePowerChar_congr_rem {p s u v : PTm n}
    (h : Γ ⊢[PRAAx] rem u (primePowerModulus p s) ≐ rem v (primePowerModulus p s)) :
    Γ ⊢[PRAAx] primePowerChar p s u ≐ primePowerChar p s v := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · have hp2 : ((p ≐ two) :: Γ) ⊢[PRAAx] p ≐ two := Prf.hyp0
    have hmod := primePowerModulus_of_eq_two (s := s) hp2
    have h' : ((p ≐ two) :: Γ) ⊢[PRAAx] rem u ((two * two) * pw two s) ≐ rem v ((two * two) * pw two s) :=
      (congrAp2 remF (.eqRefl u) hmod.eqSymm).eqTrans (h.wk.eqTrans (congrAp2 remF (.eqRefl v) hmod))
    have hdyad : ((p ≐ two) :: Γ) ⊢[PRAAx] dyadicPowerChar s u ≐ dyadicPowerChar s v :=
      congrAp2 remF (principalSubgroupLog_congr_rem (dyadicSignFlip_congr_rem h')) (.eqRefl _)
    exact (primePowerChar_of_eq_two hp2).eqTrans (hdyad.eqTrans (primePowerChar_of_eq_two hp2).eqSymm)
  · have hne : (neg (p ≐ two) :: Γ) ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    have hmod := primePowerModulus_of_ne_two (s := s) hne
    have h' : (neg (p ≐ two) :: Γ) ⊢[PRAAx] rem u (p * pw p s) ≐ rem v (p * pw p s) :=
      (congrAp2 remF (.eqRefl u) hmod.eqSymm).eqTrans (h.wk.eqTrans (congrAp2 remF (.eqRefl v) hmod))
    have hpow : (neg (p ≐ two) :: Γ) ⊢[PRAAx] rem (pw u (pred p)) (p * pw p s) ≐ rem (pw v (pred p)) (p * pw p s) := by
      let Q : Fm PTm (n + 1) :=
        rem (pw (Syn.shift u) (var 0)) (Syn.shift p * pw (Syn.shift p) (Syn.shift s)) ≐
          rem (pw (Syn.shift v) (var 0)) (Syn.shift p * pw (Syn.shift p) (Syn.shift s))
      ipra_qfind_at (pred p) with Q [Q, rem, pw, subst_ap2, PTm.subst_mul]
      · exact rem_of_eq ((pw_zero _).eqTrans (pw_zero _).eqSymm)
      · exact (rem_of_eq (pw_succ _ _)).eqTrans
          ((Division.rem_mul_congr_all Prf.hyp0
            (Prf.wk (by
              have hs : ((neg (p ≐ two) :: Γ).map Fm.shift) ⊢[PRAAx]
                  (rem u (p * pw p s) ≐ rem v (p * pw p s)).shift := Prf.shift h'
              exact by simpa only [Syn.shift, Fm.shift, Fm.subst_eq, rem, subst_ap2, PTm.subst_mul, List.map_cons] using hs))).eqTrans
            (rem_of_eq (pw_succ _ _).eqSymm))
    have hodd : (neg (p ≐ two) :: Γ) ⊢[PRAAx] oddPrimePowerChar p s u ≐ oddPrimePowerChar p s v :=
      congrAp2 remF (congrMul (.eqRefl _) (principalSubgroupLog_congr_rem hpow)) (.eqRefl _)
    exact (primePowerChar_of_ne_two hne).eqTrans (hodd.eqTrans (primePowerChar_of_ne_two hne).eqSymm)

/-- `primePowerChar p s 1 = 0`. -/
theorem primePowerChar_one {p s : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] primePowerChar p s one ≐ zero := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · have hp2 : ((p ≐ two) :: Γ) ⊢[PRAAx] p ≐ two := Prf.hyp0
    have hflip : ((p ≐ two) :: Γ) ⊢[PRAAx] dyadicSignFlip s one ≐ one := by
      unfold dyadicSignFlip
      have hq : ((p ≐ two) :: Γ) ⊢[PRAAx] quo (rem one (two * two)) two ≐ zero :=
        (congrAp2 quoF (Euler.rem_small two_le_four two_le_four) (.eqRefl two)).eqTrans
          (Division.div_mod_of_lt Common.two_pos (by ipra_le!)).andE₁
      ipra_rw [hq, pw_zero] using [pw]
      exact Common.mul_one_right one
    refine (primePowerChar_of_eq_two hp2).eqTrans ?_
    unfold dyadicPowerChar
    exact (congrAp2 remF ((principalSubgroupLog_congr_rem (rem_of_eq hflip)).eqTrans
      (principalSubgroupLog_one two_le_four (pw_one_le Common.one_le_two s)
        dyadic_gen_rem_four (dyadic_gen_coprime s) (dyadic_gen_order s))) (.eqRefl _)).eqTrans (rem_zero _)
  · have hne : (neg (p ≐ two) :: Γ) ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    have h3 := OddPrimePowerGenerator.three_le_of_prime_ne_two hp.wk hne
    have hR : (neg (p ≐ two) :: Γ) ⊢[PRAAx] le one (pw p s) :=
      pw_one_le (le_trans Common.one_le_two hp.andE₁.wk) s
    have h1p : (neg (p ≐ two) :: Γ) ⊢[PRAAx] rem (one + p) p ≐ one :=
      (rem_of_eq (by ipra_ring : _ ⊢[PRAAx] one + p ≐ one + p * one)).eqTrans
        ((Division.rem_add_mul one p one).eqTrans (Euler.rem_small hp.andE₁.wk hp.andE₁.wk))
    have hlog1 : (neg (p ≐ two) :: Γ) ⊢[PRAAx] principalSubgroupLog p (pw p s) (one + p) (pw one (pred p)) ≐ zero :=
      (principalSubgroupLog_congr_rem (rem_of_eq (Order.pw_one_base (pred p)))).eqTrans
        (principalSubgroupLog_one hp.andE₁.wk hR h1p
          (OddPrimePowerGenerator.one_add_prime_coprime p s)
          (OddPrimePowerGenerator.one_add_prime_order p s hp.wk h3))
    refine (primePowerChar_of_ne_two hne).eqTrans ?_
    unfold oddPrimePowerChar
    exact (rem_of_eq ((congrMul (.eqRefl _) hlog1).eqTrans (mul_zero _))).eqTrans (rem_zero _)

/-- Any residue congruent to `1` modulo `primePowerModulus p s` maps to `0`. -/
theorem primePowerChar_of_rem_one {p s u : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] rem u (primePowerModulus p s) ≐ rem one (primePowerModulus p s)) :
    Γ ⊢[PRAAx] primePowerChar p s u ≐ zero :=
  (primePowerChar_congr_rem h).eqTrans (primePowerChar_one hp)

/-- The canonical generator `primePowerGenerator p` is a unit modulo `primePowerModulus p s`
and satisfies `primePowerChar p s (primePowerGenerator p) = rem 1 (p^s)`. -/
theorem primePowerChar_generator {p s : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] (gcd (primePowerModulus p s) (primePowerGenerator p) ≐ one) ⋏
      (primePowerChar p s (primePowerGenerator p) ≐ rem one (pw p s)) := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · have hp2 : ((p ≐ two) :: Γ) ⊢[PRAAx] p ≐ two := Prf.hyp0
    have hmod := primePowerModulus_of_eq_two (s := s) hp2
    have hgen := primePowerGenerator_of_eq_two hp2
    have hcop : ((p ≐ two) :: Γ) ⊢[PRAAx] gcd (primePowerModulus p s) (primePowerGenerator p) ≐ one :=
      (Gcd.congrGcd hmod hgen).eqTrans (Gcd.coprime_symm (dyadic_gen_coprime s))
    have hflip : ((p ≐ two) :: Γ) ⊢[PRAAx] dyadicSignFlip s (num 5) ≐ num 5 := by
      unfold dyadicSignFlip
      have hq : ((p ≐ two) :: Γ) ⊢[PRAAx] quo (rem (num 5) (two * two)) two ≐ zero :=
        (congrAp2 quoF dyadic_gen_rem_four (.eqRefl two)).eqTrans
          (Division.div_mod_of_lt Common.two_pos (by ipra_le!)).andE₁
      ipra_rw [hq, pw_zero] using [pw]
      exact Common.mul_one_right _
    have hlog := (principalSubgroupLog_congr_rem (rem_of_eq hflip)).eqTrans
      (principalSubgroupLog_gen two_le_four (pw_one_le Common.one_le_two s)
        dyadic_gen_rem_four (dyadic_gen_coprime s) (dyadic_gen_order s))
    have hsub : ((p ≐ two) :: Γ) ⊢[PRAAx] primePowerChar p s (primePowerGenerator p) ≐ dyadicPowerChar s (num 5) :=
      (primePowerChar_of_eq_two hp2).eqTrans
        (congrAp2 remF (principalSubgroupLog_congr_rem (dyadicSignFlip_congr_rem (rem_of_eq hgen))) (.eqRefl _))
    have hdyad : ((p ≐ two) :: Γ) ⊢[PRAAx] dyadicPowerChar s (num 5) ≐ rem one (pw two s) :=
      (congrAp2 remF hlog (.eqRefl _)).eqTrans (rem_rem_of_dvd (dvd_refl _))
    exact .andI hcop (hsub.eqTrans (hdyad.eqTrans (congrAp2 remF (.eqRefl one) (congrPw hp2.eqSymm (.eqRefl s)))))
  · have hne : (neg (p ≐ two) :: Γ) ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    have h3 := OddPrimePowerGenerator.three_le_of_prime_ne_two hp.wk hne
    have hR : (neg (p ≐ two) :: Γ) ⊢[PRAAx] le one (pw p s) :=
      pw_one_le (le_trans Common.one_le_two hp.andE₁.wk) s
    have hmod := primePowerModulus_of_ne_two (s := s) hne
    have hgen := primePowerGenerator_of_ne_two hne
    have hcop : (neg (p ≐ two) :: Γ) ⊢[PRAAx] gcd (primePowerModulus p s) (primePowerGenerator p) ≐ one :=
      (Gcd.congrGcd hmod hgen).eqTrans
        (Gcd.coprime_symm (OddPrimePowerGenerator.one_add_prime_coprime p s))
    have h1p : (neg (p ≐ two) :: Γ) ⊢[PRAAx] rem (one + p) p ≐ one :=
      (rem_of_eq (by ipra_ring : _ ⊢[PRAAx] one + p ≐ one + p * one)).eqTrans
        ((Division.rem_add_mul one p one).eqTrans (Euler.rem_small hp.andE₁.wk hp.andE₁.wk))
    have hval : (neg (p ≐ two) :: Γ) ⊢[PRAAx] primePowerChar p s (primePowerGenerator p) ≐ rem one (pw p s) := by
      refine .orE (zero_or_succ s) ?_ ?_
      · have hR1 : ((s ≐ zero) :: neg (p ≐ two) :: Γ) ⊢[PRAAx] pw p s ≐ one :=
          (congrPw (.eqRefl p) Prf.hyp0).eqTrans (pw_zero p)
        exact (primePowerChar_of_ne_two hne.wk).eqTrans ((congrAp2 remF (.eqRefl _) hR1).eqTrans
          ((Euler.rem_one _).eqTrans ((congrAp2 remF (.eqRefl one) hR1).eqTrans (Euler.rem_one one)).eqSymm))
      · let Δ := (s ≐ succ (pred s)) :: neg (p ≐ two) :: Γ
        have hR2 : Δ ⊢[PRAAx] le two (pw p s) :=
          le_trans hp.andE₁.wk.wk (le_base_pw (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)))
        have hlog_pow : Δ ⊢[PRAAx]
            principalSubgroupLog p (pw p s) (one + p) (pw (one + p) (pred p)) ≐ rem (pred p) (pw p s) :=
          principalSubgroupLog_pow_gen hp.andE₁.wk.wk hR.wk h1p.wk
            (OddPrimePowerGenerator.one_add_prime_coprime p s)
            (OddPrimePowerGenerator.one_add_prime_order p s hp.wk.wk h3.wk)
        have hinv := PowerResidue.inv_spec hR2 (pred_prime_coprime_pow s hp.wk.wk)
        have hcong : Δ ⊢[PRAAx] primePowerChar p s (primePowerGenerator p) ≐ oddPrimePowerChar p s (one + p) :=
          (primePowerChar_congr_rem (p := p) (s := s) (u := primePowerGenerator p) (v := one + p)
            (rem_of_eq hgen.wk)).eqTrans (primePowerChar_of_ne_two hne.wk)
        refine hcong.eqTrans ?_
        unfold oddPrimePowerChar
        exact (rem_mul_congr_both (Euler.N_pos hR2) (.eqRefl _)
          ((rem_of_eq hlog_pow).eqTrans (rem_rem_of_dvd (dvd_refl _)))).eqTrans
          ((rem_of_eq (mul_comm _ _)).eqTrans hinv)
    exact .andI hcop hval

/-- `primePowerChar p s` maps products of units modulo `primePowerModulus p s`
to sums modulo `p^s`. -/
theorem primePowerChar_mul {p s u v : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] gcd (primePowerModulus p s) u ≐ one)
    (hv : Γ ⊢[PRAAx] gcd (primePowerModulus p s) v ≐ one) :
    Γ ⊢[PRAAx] primePowerChar p s (u * v) ≐
      rem (primePowerChar p s u + primePowerChar p s v) (pw p s) := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · let Δ := (p ≐ two) :: Γ
    have hp2 : Δ ⊢[PRAAx] p ≐ two := Prf.hyp0
    have hmod := primePowerModulus_of_eq_two (s := s) hp2
    have hu' : Δ ⊢[PRAAx] gcd ((two * two) * pw two s) u ≐ one :=
      (Gcd.congrGcd hmod.eqSymm (.eqRefl u)).eqTrans hu.wk
    have hv' : Δ ⊢[PRAAx] gcd ((two * two) * pw two s) v ≐ one :=
      (Gcd.congrGcd hmod.eqSymm (.eqRefl v)).eqTrans hv.wk
    have hfu := dyadicSignFlip_rem_four s u (odd_of_coprime_dyadic hu')
    have hfv := dyadicSignFlip_rem_four s v (odd_of_coprime_dyadic hv')
    have hmul_flip := dyadicSignFlip_mul (s := s) (odd_of_coprime_dyadic hu') (odd_of_coprime_dyadic hv')
    have hadd := (principalSubgroupLog_congr_rem hmul_flip).eqTrans
      (principalSubgroupLog_mul two_le_four (pw_one_le Common.one_le_two s)
        dyadic_gen_rem_four (dyadic_gen_coprime s) (dyadic_gen_order s) hfu hfv)
    have hdyad_mul : Δ ⊢[PRAAx] dyadicPowerChar s (u * v) ≐
        rem (dyadicPowerChar s u + dyadicPowerChar s v) (pw two s) := by
      unfold dyadicPowerChar
      exact (congrAp2 remF hadd (.eqRefl _)).eqTrans
        ((rem_rem_of_dvd (dvd_refl (pw two s))).eqTrans
          (Division.rem_add_congr_all
            (rem_rem_of_dvd (x := principalSubgroupLog (two * two) (pw two s) (num 5) (dyadicSignFlip s u))
              (dvd_refl (pw two s))).eqSymm
            (rem_rem_of_dvd (x := principalSubgroupLog (two * two) (pw two s) (num 5) (dyadicSignFlip s v))
              (dvd_refl (pw two s))).eqSymm))
    exact (primePowerChar_of_eq_two hp2).eqTrans
      (hdyad_mul.eqTrans (congrAp2 remF
        (congrAdd (primePowerChar_of_eq_two hp2).eqSymm (primePowerChar_of_eq_two hp2).eqSymm)
        (congrPw hp2.eqSymm (.eqRefl s))))
  · let Δ := neg (p ≐ two) :: Γ
    have hne : Δ ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    have h3 := OddPrimePowerGenerator.three_le_of_prime_ne_two hp.wk hne
    have hR : (neg (p ≐ two) :: Γ) ⊢[PRAAx] le one (pw p s) :=
      pw_one_le (le_trans Common.one_le_two hp.andE₁.wk) s
    have hup : Δ ⊢[PRAAx] gcd p u ≐ one := (coprime_prime_of_coprime_primePowerModulus hu).wk
    have hvp : Δ ⊢[PRAAx] gcd p v ≐ one := (coprime_prime_of_coprime_primePowerModulus hv).wk
    have hfu := fermat_pred_rem_one hp.wk hup
    have hfv := fermat_pred_rem_one hp.wk hvp
    have h1p : Δ ⊢[PRAAx] rem (one + p) p ≐ one :=
      (rem_of_eq (by ipra_ring : _ ⊢[PRAAx] one + p ≐ one + p * one)).eqTrans
        ((Division.rem_add_mul one p one).eqTrans (Euler.rem_small hp.andE₁.wk hp.andE₁.wk))
    have hadd := (principalSubgroupLog_congr_rem (rem_of_eq (pw_mul_bases u v (pred p)))).eqTrans
      (principalSubgroupLog_mul hp.andE₁.wk hR h1p
        (OddPrimePowerGenerator.one_add_prime_coprime p s)
        (OddPrimePowerGenerator.one_add_prime_order p s hp.wk h3) hfu hfv)
    let iv := PowerResidue.inv (pred p) (pw p s)
    let Lu := principalSubgroupLog p (pw p s) (one + p) (pw u (pred p))
    let Lv := principalSubgroupLog p (pw p s) (one + p) (pw v (pred p))
    have hRpos := Common.pos_of_one_le hR
    have hodd_mul : Δ ⊢[PRAAx] oddPrimePowerChar p s (u * v) ≐
        rem (oddPrimePowerChar p s u + oddPrimePowerChar p s v) (pw p s) := by
      unfold oddPrimePowerChar
      have h1 := rem_mul_congr_both hRpos (.eqRefl (rem iv (pw p s)))
        ((rem_of_eq hadd).eqTrans (rem_rem_of_dvd (dvd_refl _)))
      have h2 : Δ ⊢[PRAAx] rem (iv * (Lu + Lv)) (pw p s) ≐
          rem (iv * Lu + iv * Lv) (pw p s) := rem_of_eq (by ipra_ring)
      have h3' : Δ ⊢[PRAAx] rem (iv * Lu + iv * Lv) (pw p s) ≐
          rem (rem (iv * Lu) (pw p s) + rem (iv * Lv) (pw p s)) (pw p s) :=
        Division.rem_add_congr_all
          (rem_rem_of_dvd (x := iv * Lu) (dvd_refl (pw p s))).eqSymm
          (rem_rem_of_dvd (x := iv * Lv) (dvd_refl (pw p s))).eqSymm
      exact h1.eqTrans (h2.eqTrans h3')
    exact (primePowerChar_of_ne_two hne).eqTrans
      (hodd_mul.eqTrans (congrAp2 remF
        (congrAdd (primePowerChar_of_ne_two hne).eqSymm (primePowerChar_of_ne_two hne).eqSymm)
        (.eqRefl _)))


/-- `primePowerChar p s` maps products of units coprime to `p` to sums modulo `p^s`. -/
theorem primePowerChar_mul_of_coprime_prime {p s u v : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] gcd p u ≐ one) (hv : Γ ⊢[PRAAx] gcd p v ≐ one) :
    Γ ⊢[PRAAx] primePowerChar p s (u * v) ≐
      rem (primePowerChar p s u + primePowerChar p s v) (pw p s) :=
  primePowerChar_mul hp
    (coprime_primePowerModulus_of_coprime_prime hu)
    (coprime_primePowerModulus_of_coprime_prime hv)

#print axioms subst_principalSubgroupLog
#print axioms principalSubgroupLog_congr_rem
#print axioms principalSubgroupLog_pow_gen
#print axioms principalSubgroupLog_one
#print axioms principalSubgroupLog_gen
#print axioms principalSubgroupLog_mul
#print axioms primePowerCharTag_at
#print axioms primePowerModulus_one_le
#print axioms primePowerModulus_two_le
#print axioms primePowerModulus_eq_pow_two
#print axioms primePowerModulus_eq_pow_odd
#print axioms coprime_primePowerModulus_of_coprime_prime
#print axioms coprime_prime_of_coprime_primePowerModulus
#print axioms primePowerChar_lt
#print axioms primePowerChar_congr_rem
#print axioms primePowerChar_one
#print axioms primePowerChar_of_rem_one
#print axioms primePowerChar_generator
#print axioms primePowerChar_mul
#print axioms primePowerChar_mul_of_coprime_prime

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
