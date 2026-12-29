import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CompositeCyclicCharacters

/-! # Constructive two-modulus Chinese remainder term and prime-power surjectivity

Provides an explicit primitive-recursive two-modulus CRT term `crtSolve A B r s`
(via bounded search below `crtLcm A B := A * quo B (gcd A B)` backed by
`Foundations.ChineseRemainder.crt_exists_at` and `crt_unique_all`), proving:

1. `dvd_crtLcm_left`, `dvd_crtLcm_right`, `crtLcm_one_le`, `crtLcm_of_coprime`.
2. `crtSolve_spec`, `crtSolve_lt`, `crtSolve_rem_left`, `crtSolve_rem_right`,
   `crtSolve_unique`, `crtSolve_congr`, and `crtSolve_coprime_of_units`.
3. Coprime specializations `crtSolve_of_coprime` and `crtSolve_unit_of_coprime`.
4. Constructive surjectivity and CRT lifting for `primePowerChar p s`
   (both odd primes `p ≥ 3` and `p = 2`):
   - `coprime_primePowerModulus_of_coprime_base`
   - `primePowerChar_surj_witness` / `primePowerChar_surj_spec`
   - `primePowerChar_crt_surj_witness` / `primePowerChar_crt_surj_spec`
   - `primePowerChar_not_dvd_at_one`

All proofs stay strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_mul_left coprime_mul_right coprime_one coprime_pow_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Two-modulus LCM and constructive CRT term
-- ============================================================================

/-- Two-modulus least common multiple `A * (B / gcd(A, B))`. -/
def crtLcm (A B : PTm n) : PTm n :=
  A * quo B (gcd A B)

@[simp] theorem subst_crtLcm {m : ℕ} (σ : Fin n → PTm m) (A B : PTm n) :
    Syn.subst σ (crtLcm A B) = crtLcm (Syn.subst σ A) (Syn.subst σ B) := by
  simp only [crtLcm, quo, PTm.subst_mul, subst_ap2, Gcd.subst_gcd]

private theorem rem_one_eq_zero (t : PTm n) : Γ ⊢[PRAAx] rem t one ≐ zero :=
  le_antisymm
    (Common.le_of_lt_succ (div_mod_at (x := t) (Common.succ_pos zero)).andE₂)
    (zero_le _)

private theorem quo_one_eq_self (t : PTm n) : Γ ⊢[PRAAx] quo t one ≐ t :=
  (one_mul _).eqSymm.eqTrans
    ((add_zero _).eqSymm.eqTrans
      ((congrAdd (.eqRefl _) (rem_one_eq_zero t).eqSymm).eqTrans (div_mod_eq t one).eqSymm))

theorem dvd_crtLcm_left (A B : PTm n) : Γ ⊢[PRAAx] dvd A (crtLcm A B) :=
  dvd_of_multiple (.eqRefl (A * quo B (gcd A B)))

theorem dvd_crtLcm_right {A B : PTm n} (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] dvd B (crtLcm A B) := by
  have hg := Foundations.ChineseRemainder.gcd_pos (B := B) (Common.pos_of_one_le hA)
  have hd := Gcd.gcd_dvd_all (Γ := Γ) A B
  have eA : Γ ⊢[PRAAx] A ≐ gcd A B * quo A (gcd A B) := factor_of_dvd hd.andE₁
  have eB : Γ ⊢[PRAAx] B ≐ gcd A B * quo B (gcd A B) := factor_of_dvd hd.andE₂
  have hlcm : Γ ⊢[PRAAx] crtLcm A B ≐ B * quo A (gcd A B) := by
    unfold crtLcm
    exact (congrMul eA (.eqRefl _)).eqTrans
      ((by ipra_ring : _ ⊢[PRAAx] gcd A B * quo A (gcd A B) * quo B (gcd A B) ≐
          (gcd A B * quo B (gcd A B)) * quo A (gcd A B)).eqTrans
        (congrMul eB.eqSymm (.eqRefl _)))
  exact dvd_of_multiple hlcm

theorem crtLcm_one_le {A B : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (crtLcm A B) := by
  have eB : Γ ⊢[PRAAx] B ≐ gcd A B * quo B (gcd A B) :=
    factor_of_dvd (Gcd.gcd_dvd_all (Γ := Γ) A B).andE₂
  have hq : Γ ⊢[PRAAx] le one (quo B (gcd A B)) := by
    refine .orE (zero_or_succ (quo B (gcd A B))) ?_ ?_
    · have hB0 : ((quo B (gcd A B) ≐ zero) :: Γ) ⊢[PRAAx] B ≐ zero :=
        eB.wk.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))
      exact lt_zero_absurd _ (le_congr (.eqRefl one) hB0 hB.wk)
    · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)
  exact Common.one_le_mul A (quo B (gcd A B)) hA hq

theorem crtLcm_of_coprime {A B : PTm n} (hcop : Γ ⊢[PRAAx] gcd A B ≐ one) :
    Γ ⊢[PRAAx] crtLcm A B ≐ A * B := by
  unfold crtLcm
  exact congrMul (.eqRefl A) ((congrAp2 quoF (.eqRefl B) hcop).eqTrans (quo_one_eq_self B))

private def crtParams (A B r s : PTm n) : PTm n :=
  pairT A (pairT r (pairT B s))

private def crtSearchBody : PTm 2 :=
  let A := fstT (var 1)
  let r := fstT (sndT (var 1))
  let B := fstT (sndT (sndT (var 1)))
  let s := sndT (sndT (sndT (var 1)))
  monus one (eqb (rem (var 0) A) (rem r A) * eqb (rem (var 0) B) (rem s B))

private theorem crtSearchBody_at (A B r s u : PTm n) :
    Γ ⊢[PRAAx] inst2 crtSearchBody u (crtParams A B r s) ≐
      monus one (eqb (rem u A) (rem r A) * eqb (rem u B) (rem s B)) := by
  simp only [crtSearchBody, crtParams, inst2, rem, subst_ap2, subst_eqb, subst_fstT,
    subst_sndT, PTm.subst_mul, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, one]
  have h1 : Γ ⊢[PRAAx] fstT (pairT A (pairT r (pairT B s))) ≐ A := fst_pair _ _
  have h2 : Γ ⊢[PRAAx] sndT (pairT A (pairT r (pairT B s))) ≐ pairT r (pairT B s) := snd_pair _ _
  have hr : Γ ⊢[PRAAx] fstT (sndT (pairT A (pairT r (pairT B s)))) ≐ r :=
    (congrFst h2).eqTrans (fst_pair _ _)
  have h3 : Γ ⊢[PRAAx] sndT (sndT (pairT A (pairT r (pairT B s)))) ≐ pairT B s :=
    (congrSnd h2).eqTrans (snd_pair _ _)
  have hB : Γ ⊢[PRAAx] fstT (sndT (sndT (pairT A (pairT r (pairT B s))))) ≐ B :=
    (congrFst h3).eqTrans (fst_pair _ _)
  have hs : Γ ⊢[PRAAx] sndT (sndT (sndT (pairT A (pairT r (pairT B s))))) ≐ s :=
    (congrSnd h3).eqTrans (snd_pair _ _)
  exact congrMonus (.eqRefl one)
    (congrMul
      (Common.congrEqb (congrAp2 remF (.eqRefl u) h1) (congrAp2 remF hr h1))
      (Common.congrEqb (congrAp2 remF (.eqRefl u) hB) (congrAp2 remF hs hB)))

/-- Explicit primitive-recursive least solution `u < crtLcm A B` to
`u ≡ r (mod A)` and `u ≡ s (mod B)`. -/
def crtSolve (A B r s : PTm n) : PTm n :=
  Search.mu crtSearchBody (crtLcm A B) (crtParams A B r s)

@[simp] theorem subst_crtSolve {m : ℕ} (σ : Fin n → PTm m) (A B r s : PTm n) :
    Syn.subst σ (crtSolve A B r s) =
      crtSolve (Syn.subst σ A) (Syn.subst σ B) (Syn.subst σ r) (Syn.subst σ s) := by
  simp only [crtSolve, Search.mu, crtParams, subst_ap2, subst_crtLcm, subst_pairT]

private theorem pair_eq_of_monus_eqb_zero {a b c d : PTm n}
    (h : Γ ⊢[PRAAx] monus one (eqb a b * eqb c d) ≐ zero) :
    Γ ⊢[PRAAx] (a ≐ b) ⋏ (c ≐ d) := by
  have h1 : Γ ⊢[PRAAx] eqb a b ≐ one := by
    refine .orE (Common.eqb_zero_or_one a b) ?_ Prf.hyp0
    have hz : ((eqb a b ≐ zero) :: Γ) ⊢[PRAAx] one ≐ zero :=
      ((congrMonus (.eqRefl one)
        ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (monus_zero one)).eqSymm.eqTrans h.wk
    exact .botE _ (succ_ne_zero hz)
  have h2 : Γ ⊢[PRAAx] eqb c d ≐ one := by
    refine .orE (Common.eqb_zero_or_one c d) ?_ Prf.hyp0
    have hz : ((eqb c d ≐ zero) :: Γ) ⊢[PRAAx] one ≐ zero :=
      ((congrMonus (.eqRefl one)
        ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))).eqTrans (monus_zero one)).eqSymm.eqTrans h.wk
    exact .botE _ (succ_ne_zero hz)
  exact .andI (Common.eq_of_eqb h1) (Common.eq_of_eqb h2)

/-- Full specification of `crtSolve`: unique least solution `< crtLcm A B`
matching both remainders when compatible modulo `gcd(A, B)`. -/
theorem crtSolve_spec {A B r s : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] rem r (gcd A B) ≐ rem s (gcd A B)) :
    Γ ⊢[PRAAx] lt (crtSolve A B r s) (crtLcm A B) ⋏
      (rem (crtSolve A B r s) A ≐ rem r A) ⋏
      (rem (crtSolve A B r s) B ≐ rem s B) := by
  have hex := Foundations.ChineseRemainder.crt_exists_at
    (Common.pos_of_one_le hA) (Common.pos_of_one_le hB) hc
  refine Prf.exE hex ?_
  let A' := Syn.shift A
  let B' := Syn.shift B
  let r' := Syn.shift r
  let s' := Syn.shift s
  let φ := rem (var 0) A' ≐ rem r' A' ⋏ rem (var 0) B' ≐ rem s' B'
  let Δ := φ :: Γ.map Fm.shift
  have hA' : Δ ⊢[PRAAx] le one A' :=
    Prf.wk (by simpa only [A', Syn.shift, Fm.shift, subst_le, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.shift hA)
  have hB' : Δ ⊢[PRAAx] le one B' :=
    Prf.wk (by simpa only [B', Syn.shift, Fm.shift, subst_le, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.shift hB)
  have hlcm1 : Δ ⊢[PRAAx] le one (crtLcm A' B') := crtLcm_one_le hA' hB'
  let w := rem (var 0) (crtLcm A' B')
  have hw_lt : Δ ⊢[PRAAx] lt w (crtLcm A' B') :=
    (div_mod_at (x := var 0) (Common.pos_of_one_le hlcm1)).andE₂
  have hwr : Δ ⊢[PRAAx] rem w A' ≐ rem r' A' :=
    (rem_rem_of_dvd (dvd_crtLcm_left A' B')).eqTrans Prf.hyp0.andE₁
  have hws : Δ ⊢[PRAAx] rem w B' ≐ rem s' B' :=
    (rem_rem_of_dvd (dvd_crtLcm_right hA')).eqTrans Prf.hyp0.andE₂
  have hbody0 : Δ ⊢[PRAAx] inst2 crtSearchBody w (crtParams A' B' r' s') ≐ zero :=
    (crtSearchBody_at A' B' r' s' w).eqTrans
      ((congrMonus (.eqRefl one)
        ((congrMul (eqb_of_eq hwr) (eqb_of_eq hws)).eqTrans (one_mul one))).eqTrans
        (monus_self one))
  have hfound := Search.search_found hbody0 hw_lt
  have hmu_zero : Δ ⊢[PRAAx]
      monus one (eqb (rem (crtSolve A' B' r' s') A') (rem r' A') *
        eqb (rem (crtSolve A' B' r' s') B') (rem s' B')) ≐ zero :=
    (crtSearchBody_at A' B' r' s' (crtSolve A' B' r' s')).eqSymm.eqTrans hfound.andE₂.andE₁
  have hrems := pair_eq_of_monus_eqb_zero hmu_zero
  have hres : Δ ⊢[PRAAx]
      lt (crtSolve A' B' r' s') (crtLcm A' B') ⋏
        (rem (crtSolve A' B' r' s') A' ≐ rem r' A') ⋏
        (rem (crtSolve A' B' r' s') B' ≐ rem s' B') :=
    .andI hfound.andE₁ hrems
  simpa only [Δ, φ, A', B', r', s', Syn.shift, Fm.shift, Fm.subst_and, Fm.subst_eq, subst_lt, rem,
    subst_ap2, subst_crtSolve, subst_crtLcm] using hres

theorem crtSolve_lt {A B r s : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] rem r (gcd A B) ≐ rem s (gcd A B)) :
    Γ ⊢[PRAAx] lt (crtSolve A B r s) (crtLcm A B) :=
  (crtSolve_spec hA hB hc).andE₁

theorem crtSolve_rem_left {A B r s : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] rem r (gcd A B) ≐ rem s (gcd A B)) :
    Γ ⊢[PRAAx] rem (crtSolve A B r s) A ≐ rem r A :=
  (crtSolve_spec hA hB hc).andE₂.andE₁

theorem crtSolve_rem_right {A B r s : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] rem r (gcd A B) ≐ rem s (gcd A B)) :
    Γ ⊢[PRAAx] rem (crtSolve A B r s) B ≐ rem s B :=
  (crtSolve_spec hA hB hc).andE₂.andE₂

/-- Uniqueness of `crtSolve` among representatives strictly below `crtLcm A B`. -/
theorem crtSolve_unique {A B r s y : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] rem r (gcd A B) ≐ rem s (gcd A B))
    (hylt : Γ ⊢[PRAAx] lt y (crtLcm A B))
    (hyA : Γ ⊢[PRAAx] rem y A ≐ rem r A)
    (hyB : Γ ⊢[PRAAx] rem y B ≐ rem s B) :
    Γ ⊢[PRAAx] y ≐ crtSolve A B r s := by
  have hspec := crtSolve_spec hA hB hc
  have hpos := Common.pos_of_one_le (crtLcm_one_le hA hB)
  have hmod := Foundations.ChineseRemainder.crt_unique_all
    (hyA.eqTrans hspec.andE₂.andE₁.eqSymm)
    (hyB.eqTrans hspec.andE₂.andE₂.eqSymm)
  exact (Division.div_mod_of_lt hpos hylt).andE₂.eqSymm.eqTrans
    (hmod.eqTrans (Division.div_mod_of_lt hpos hspec.andE₁).andE₂)

/-- Congruence of `crtSolve` in the target residues `(r, s)`. -/
theorem crtSolve_congr {A B r r' s s' : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] rem r (gcd A B) ≐ rem s (gcd A B))
    (hr : Γ ⊢[PRAAx] rem r A ≐ rem r' A)
    (hs : Γ ⊢[PRAAx] rem s B ≐ rem s' B) :
    Γ ⊢[PRAAx] crtSolve A B r s ≐ crtSolve A B r' s' := by
  have hd := Gcd.gcd_dvd_all (Γ := Γ) A B
  have hc' : Γ ⊢[PRAAx] rem r' (gcd A B) ≐ rem s' (gcd A B) :=
    (rem_rem_of_dvd hd.andE₁).eqSymm.eqTrans
      (((rem_of_eq hr.eqSymm).eqTrans (rem_rem_of_dvd hd.andE₁)).eqTrans
        (hc.eqTrans ((rem_rem_of_dvd hd.andE₂).eqSymm.eqTrans
          ((rem_of_eq hs).eqTrans (rem_rem_of_dvd hd.andE₂)))))
  have hspec := crtSolve_spec hA hB hc
  exact crtSolve_unique hA hB hc' hspec.andE₁
    (hspec.andE₂.andE₁.eqTrans hr)
    (hspec.andE₂.andE₂.eqTrans hs)

/-- If `r` is a unit mod `A` and `s` is a unit mod `B`, then `crtSolve A B r s`
is a unit mod `crtLcm A B`. -/
theorem crtSolve_coprime_of_units {A B r s : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] rem r (gcd A B) ≐ rem s (gcd A B))
    (hr : Γ ⊢[PRAAx] gcd A r ≐ one) (hs : Γ ⊢[PRAAx] gcd B s ≐ one) :
    Γ ⊢[PRAAx] gcd (crtLcm A B) (crtSolve A B r s) ≐ one := by
  let u := crtSolve A B r s
  have hspec := crtSolve_spec hA hB hc
  have huA : Γ ⊢[PRAAx] gcd A u ≐ one :=
    (Gcd.coprime_symm ((Euler.gcd_remainder_left (Common.pos_of_one_le hA) u).eqSymm.eqTrans
      ((Gcd.congrGcd hspec.andE₂.andE₁ (.eqRefl A)).eqTrans
        ((Euler.gcd_remainder_left (Common.pos_of_one_le hA) r).eqTrans (Gcd.coprime_symm hr)))))
  have huB : Γ ⊢[PRAAx] gcd B u ≐ one :=
    (Gcd.coprime_symm ((Euler.gcd_remainder_left (Common.pos_of_one_le hB) u).eqSymm.eqTrans
      ((Gcd.congrGcd hspec.andE₂.andE₂ (.eqRefl B)).eqTrans
        ((Euler.gcd_remainder_left (Common.pos_of_one_le hB) s).eqTrans (Gcd.coprime_symm hs)))))
  have hqB : Γ ⊢[PRAAx] gcd (quo B (gcd A B)) u ≐ one :=
    Gcd.coprime_divisors huB
      (dvd_of_multiple ((factor_of_dvd (Gcd.gcd_dvd_all (Γ := Γ) A B).andE₂).eqTrans (mul_comm _ _)))
      (dvd_refl u)
  exact coprime_mul_left huA hqB

/-- Coprime two-modulus specialization of `crtSolve_spec`. -/
theorem crtSolve_of_coprime {A B r s : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hcop : Γ ⊢[PRAAx] gcd A B ≐ one) :
    Γ ⊢[PRAAx] lt (crtSolve A B r s) (A * B) ⋏
      (rem (crtSolve A B r s) A ≐ rem r A) ⋏
      (rem (crtSolve A B r s) B ≐ rem s B) := by
  have hc : Γ ⊢[PRAAx] rem r (gcd A B) ≐ rem s (gcd A B) :=
    (congrAp2 remF (.eqRefl r) hcop).eqTrans
      ((rem_one_eq_zero r).eqTrans
        ((rem_one_eq_zero s).eqSymm.eqTrans (congrAp2 remF (.eqRefl s) hcop.eqSymm)))
  have hspec := crtSolve_spec hA hB hc
  exact .andI (lt_congr (.eqRefl _) (crtLcm_of_coprime hcop) hspec.andE₁) hspec.andE₂

/-- Coprime two-modulus unit preservation for `crtSolve`. -/
theorem crtSolve_unit_of_coprime {A B r s : PTm n}
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hcop : Γ ⊢[PRAAx] gcd A B ≐ one)
    (hr : Γ ⊢[PRAAx] gcd A r ≐ one) (hs : Γ ⊢[PRAAx] gcd B s ≐ one) :
    Γ ⊢[PRAAx] gcd (A * B) (crtSolve A B r s) ≐ one := by
  have hc : Γ ⊢[PRAAx] rem r (gcd A B) ≐ rem s (gcd A B) :=
    (congrAp2 remF (.eqRefl r) hcop).eqTrans
      ((rem_one_eq_zero r).eqTrans
        ((rem_one_eq_zero s).eqSymm.eqTrans (congrAp2 remF (.eqRefl s) hcop.eqSymm)))
  exact (Gcd.congrGcd (crtLcm_of_coprime hcop).eqSymm (.eqRefl _)).eqTrans
    (crtSolve_coprime_of_units hA hB hc hr hs)

-- ============================================================================
-- Section 2: Constructive surjectivity and CRT lifting for `primePowerChar`
-- ============================================================================

/-- If `gcd Q p = 1` for prime `p`, then `gcd Q (primePowerModulus p s) = 1`. -/
theorem coprime_primePowerModulus_of_coprime_base {Q p s : PTm n}
    (_hp : Γ ⊢[PRAAx] prime p) (hcop : Γ ⊢[PRAAx] gcd Q p ≐ one) :
    Γ ⊢[PRAAx] gcd Q (primePowerModulus p s) ≐ one := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · let Δ := (p ≐ two) :: Γ
    have hp2 : Δ ⊢[PRAAx] p ≐ two := Prf.hyp0
    have hmod := primePowerModulus_of_eq_two (s := s) hp2
    have hQ2 : Δ ⊢[PRAAx] gcd Q two ≐ one :=
      (Gcd.congrGcd (.eqRefl Q) hp2.eqSymm).eqTrans hcop.wk
    have hQ4 : Δ ⊢[PRAAx] gcd Q (two * two) ≐ one := coprime_mul_right hQ2 hQ2
    have hQR : Δ ⊢[PRAAx] gcd Q (pw two s) ≐ one := coprime_pow_right hQ2 s
    exact (Gcd.congrGcd (.eqRefl Q) hmod).eqTrans (coprime_mul_right hQ4 hQR)
  · let Δ := neg (p ≐ two) :: Γ
    have hne : Δ ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    have hmod' : Δ ⊢[PRAAx] primePowerModulus p s ≐ pw p (succ s) :=
      (primePowerModulus_of_ne_two (s := s) hne).eqTrans
        ((mul_comm p (pw p s)).eqTrans (pw_succ p s).eqSymm)
    exact (Gcd.congrGcd (.eqRefl Q) hmod').eqTrans (coprime_pow_right hcop.wk (succ s))

/-- Explicit unit witness modulo `primePowerModulus p s` mapping to `c` under `primePowerChar p s`. -/
def primePowerChar_surj_witness (p s c : PTm n) : PTm n :=
  rem (pw (primePowerGenerator p) c) (primePowerModulus p s)

/-- `primePowerChar p s` is constructively surjective onto `[0, p^s)` for every prime `p`. -/
theorem primePowerChar_surj_spec {p s c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] lt c (pw p s)) :
    let M := primePowerModulus p s
    let u := primePowerChar_surj_witness p s c
    Γ ⊢[PRAAx] lt u M ⋏ (gcd M u ≐ one) ⋏ (primePowerChar p s u ≐ c) := by
  intro M u
  have hM1 : Γ ⊢[PRAAx] le one M := primePowerModulus_one_le hp
  have hR1 : Γ ⊢[PRAAx] le one (pw p s) := pw_one_le (le_trans Common.one_le_two hp.andE₁) s
  have hgen := primePowerChar_generator (s := s) hp
  have hult : Γ ⊢[PRAAx] lt u M := (div_mod_at (x := pw (primePowerGenerator p) c)
    (Common.pos_of_one_le hM1)).andE₂
  have hcop_pow : Γ ⊢[PRAAx] gcd M (pw (primePowerGenerator p) c) ≐ one :=
    coprime_pow_right hgen.andE₁ c
  have hucop : Γ ⊢[PRAAx] gcd M u ≐ one :=
    Gcd.coprime_symm ((Euler.gcd_remainder_left (Common.pos_of_one_le hM1) _).eqTrans
      (Gcd.coprime_symm hcop_pow))
  have hval : Γ ⊢[PRAAx] primePowerChar p s u ≐ c :=
    (primePowerChar_congr_rem (rem_rem_of_dvd (dvd_refl M))).eqTrans
      ((primePowerChar_pow c hp hgen.andE₁).eqTrans
        ((Division.rem_mul_congr_all (.eqRefl (rem c (pw p s)))
            ((rem_of_eq hgen.andE₂).eqTrans (rem_rem_of_dvd (dvd_refl _)))).eqTrans
          ((rem_of_eq (Common.mul_one_right c)).eqTrans
            (Division.div_mod_of_lt (Common.pos_of_one_le hR1) hc).andE₂)))
  exact .andI hult (.andI hucop hval)

/-- Explicit CRT unit witness modulo `Q * primePowerModulus p s` congruent to `r (mod Q)`
and mapping to `c` under `primePowerChar p s`. -/
def primePowerChar_crt_surj_witness (Q p s r c : PTm n) : PTm n :=
  crtSolve Q (primePowerModulus p s) r (pw (primePowerGenerator p) c)

/-- Constructive CRT surjectivity: for any `Q ≥ 1` coprime to prime `p`, any unit `r (mod Q)`,
and any `c < p^s`, produces a unit `u < Q * primePowerModulus p s` with `u ≡ r (mod Q)` and
`primePowerChar p s u = c`. -/
theorem primePowerChar_crt_surj_spec {Q p s r c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hcop : Γ ⊢[PRAAx] gcd Q p ≐ one) (hr : Γ ⊢[PRAAx] gcd Q r ≐ one)
    (hc : Γ ⊢[PRAAx] lt c (pw p s)) :
    let M := primePowerModulus p s
    let u := primePowerChar_crt_surj_witness Q p s r c
    Γ ⊢[PRAAx] lt u (Q * M) ⋏ (gcd (Q * M) u ≐ one) ⋏
      (rem u Q ≐ rem r Q) ⋏ (primePowerChar p s u ≐ c) := by
  intro M u
  have hM1 : Γ ⊢[PRAAx] le one M := primePowerModulus_one_le hp
  have hQM : Γ ⊢[PRAAx] gcd Q M ≐ one := coprime_primePowerModulus_of_coprime_base hp hcop
  have hgen := primePowerChar_generator (s := s) hp
  have hpow_cop : Γ ⊢[PRAAx] gcd M (pw (primePowerGenerator p) c) ≐ one :=
    coprime_pow_right hgen.andE₁ c
  have hspec := crtSolve_of_coprime (r := r) (s := pw (primePowerGenerator p) c) hQ hM1 hQM
  have hunit := crtSolve_unit_of_coprime hQ hM1 hQM hr hpow_cop
  have hsurj := primePowerChar_surj_spec hp hc
  have hval : Γ ⊢[PRAAx] primePowerChar p s u ≐ c :=
    (primePowerChar_congr_rem (hspec.andE₂.andE₂.eqTrans (rem_rem_of_dvd (dvd_refl M)).eqSymm)).eqTrans
      hsurj.andE₂.andE₂
  exact .andI hspec.andE₁ (.andI hunit (.andI hspec.andE₂.andE₁ hval))

/-- For any prime `p` and `s = succ k`, the generator witness evaluates to `1` under
`primePowerChar p (succ k)`, hence is not divisible by `p`. -/
theorem primePowerChar_not_dvd_at_one {p k : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    let M := primePowerModulus p (succ k)
    let u := primePowerChar_surj_witness p (succ k) one
    Γ ⊢[PRAAx] lt u M ⋏ (gcd M u ≐ one) ⋏
      (primePowerChar p (succ k) u ≐ one) ⋏
      neg (dvd p (primePowerChar p (succ k) u)) := by
  intro M u
  have hp2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  have hR2 : Γ ⊢[PRAAx] le two (pw p (succ k)) :=
    le_trans hp2 (le_base_pw (Common.one_le_succ k))
  have hsurj := primePowerChar_surj_spec (c := one) hp hR2
  have hnd : Γ ⊢[PRAAx] neg (dvd p (primePowerChar p (succ k) u)) :=
    .impI ((Common.not_dvd_one hp2.wk).impE (dvd_congr hsurj.andE₂.andE₂.wk Prf.hyp0))
  exact .andI hsurj.andE₁ (.andI hsurj.andE₂.andE₁ (.andI hsurj.andE₂.andE₂ hnd))

#print axioms subst_crtLcm
#print axioms subst_crtSolve
#print axioms dvd_crtLcm_left
#print axioms dvd_crtLcm_right
#print axioms crtLcm_one_le
#print axioms crtLcm_of_coprime
#print axioms crtSolve_spec
#print axioms crtSolve_lt
#print axioms crtSolve_rem_left
#print axioms crtSolve_rem_right
#print axioms crtSolve_unique
#print axioms crtSolve_congr
#print axioms crtSolve_coprime_of_units
#print axioms crtSolve_of_coprime
#print axioms crtSolve_unit_of_coprime
#print axioms coprime_primePowerModulus_of_coprime_base
#print axioms primePowerChar_surj_spec
#print axioms primePowerChar_crt_surj_spec
#print axioms primePowerChar_not_dvd_at_one

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
