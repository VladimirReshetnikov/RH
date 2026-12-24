import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Core.SumTactics

/-!
# Vandermonde Frobenius-Basis Prime-Power Divisibility in `Prf PRAAx`

General embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` imports) of the
triangular Frobenius-basis divisibility behind the Vandermonde prime-power saving highlighted in
`RH-PRIME-BANDS.md` (lines 411–420) and Section 1.3 of the December 11, 2026 ERH preprint:

1. **Fermat Difference Divisibility (`fermat_diff_dvd`, `fermat_diff_pow_dvd`)**:
   - From Fermat's little theorem (`Fermat.fermat_at`), for every prime `p` and natural `y`,
     `y ≤ y^p` and `p ∣ (y^p ∸ y)`.
   - Raising to any exponent `k` preserves prime-power divisibility: `p^k ∣ (y^p ∸ y)^k`.

2. **Frobenius Basis Column Divisibility (`frobenius_basis_entry_dvd`, `frobenius_basis_product_dvd`)**:
   - For column index `j`, decomposing `j = q · p + s` (`q = quo j p`, `s = rem j p`), the
     Frobenius-basis term `frobTerm p j y = y^{rem j p} · (y^p ∸ y)^{quo j p}` is divisible by
     `p^{quo j p}` for every integer evaluation point `y`.
   - Across any finite tuple of evaluation points `y_0, …, y_{M}` (`y(j, x)`), the product
     `∏_{j < N} frobTerm p j y(j, x)` is divisible by `p^{∑_{j < N} quo j p}`.

3. **Floor-Sum (`∑_{j < N} ⌊j / p⌋`) Exact Identities & Lower Bounds (`floor_sum_succ_mul`,
   `floor_sum_mul_lower`, `floor_sum_lower_bound`)**:
   - Exact block evaluation: `∑_{j < q · p} quo j p ≐ p · (q · (q ∸ 1) / 2)` (cleared:
     `2 · ∑_{j < q · p} quo j p ≐ p · q · pred q`).
   - Cleared lower bound for arbitrary `N`: `2 · p · ∑_{j < N} quo j p + (p ∸ 1) · N` and
     `(p · quo N p) · pred (quo N p) ≤ 2 · ∑_{j < N} quo j p`.
   - Combined corollary (`frobenius_product_dvd_block`): for `N = q · p`,
     `p^{p · quo (q * pred q) 2} ∣ ∏_{j < q · p} frobTerm p j y(j, x)`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.VandermondeFrobeniusDivisibility

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (fermat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Fermat Difference `y^p ∸ y` Divisibility -/

/-- For `1 ≤ e` and any `y`, `y ≤ y^e`. -/
theorem self_le_pw (y e : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le y (pw y e) := by
  ipra_cases (zero_or_succ y) as [hy0, hys] with [he]
  · exact le_congr hy0.eqSymm (.eqRefl _) (zero_le _)
  · let Δy : List (Fm PTm n) := (y ≐ succ (pred y)) :: Γ
    have hy1 : Δy ⊢[PRAAx] le one y :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le _))
    have he1 : Δy ⊢[PRAAx] pw y one ≐ y := Common.pw_one y
    exact le_congr he1 (.eqRefl _) (pw_le_pw_exp hy1 he)

/-- **Fermat Difference Divisibility**:
for every prime `p` and natural `y`, `p ∣ (y^p ∸ y)`. -/
theorem fermat_diff_dvd {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (y : PTm n) :
    Γ ⊢[PRAAx] dvd p (monus (pw y p) y) := by
  have hp2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp2
  have hps : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp1
  have hflt : Γ ⊢[PRAAx] rem (pw y p) p ≐ rem y p := fermat_at hp y
  have hle : Γ ⊢[PRAAx] le y (pw y p) := self_le_pw y p hp1
  have hsub : Γ ⊢[PRAAx] pw y p ≐ y + monus (pw y p) y := eq_add_of_le hle
  have dA_pair := div_mod_at (Γ := Γ) (x := pw y p) hps
  have dA := dA_pair.andE₁
  have hremA := dA_pair.andE₂
  have dB := (div_mod_at (Γ := Γ) (x := y) hps).andE₁
  have hq_le : Γ ⊢[PRAAx] le (quo y p) (quo (pw y p) p) := by
    ipra_cases (lt_or_le (quo (pw y p) p) (quo y p)) as [hlt, hge] with [dA, hremA, dB, hflt, hle]
    · let Δc : List (Fm PTm n) := lt (quo (pw y p) p) (quo y p) :: Γ
      have hmul : Δc ⊢[PRAAx] le (p * succ (quo (pw y p) p)) (p * quo y p) :=
        mul_le_mul_left p hlt
      have hcontra : Δc ⊢[PRAAx] lt (pw y p) y := by
        ipra_le sl hmul + sl hremA + 𝔞 (rem y p) with
          natEq dB - natEq dA
      exact .botE _ (le_lt_absurd _ hle hcontra)
    · exact hge
  have hq_eq : Γ ⊢[PRAAx] quo (pw y p) p ≐ quo y p + monus (quo (pw y p) p) (quo y p) :=
    eq_add_of_le hq_le
  have hfact : Γ ⊢[PRAAx] monus (pw y p) y ≐ p * monus (quo (pw y p) p) (quo y p) := by
    have hadd : Γ ⊢[PRAAx] y + monus (pw y p) y ≐ y + p * monus (quo (pw y p) p) (quo y p) := by
      ipra_lc -natEq hsub + natEq dA - natEq dB + natEq hflt + 𝔞 p * natEq hq_eq
    exact add_left_cancel hadd
  exact dvd_of_multiple hfact

/-- Raising the Fermat difference to any power `k` gives `p^k ∣ (y^p ∸ y)^k`. -/
theorem fermat_diff_pow_dvd {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (y k : PTm n) :
    Γ ⊢[PRAAx] dvd (pw p k) (pw (monus (pw y p) y) k) :=
  Common.pw_dvd_of_dvd k (fermat_diff_dvd hp y)

/-! ## Section 2: Frobenius Basis Column & Product Divisibility -/

/-- Frobenius-basis evaluation term `y^{rem j p} · (y^p ∸ y)^{quo j p}`. -/
def frobTerm (p j y : PTm n) : PTm n :=
  pw y (rem j p) * pw (monus (pw y p) y) (quo j p)

/-- Exact divisibility of each Frobenius-basis entry by `p^{quo j p}`. -/
theorem frobenius_basis_entry_dvd {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (j y : PTm n) :
    Γ ⊢[PRAAx] dvd (pw p (quo j p)) (frobTerm p j y) := by
  unfold frobTerm
  have hd := fermat_diff_pow_dvd hp y (quo j p)
  exact dvd_congr (mul_comm _ _) (dvd_mul_all (pw y (rem j p)) hd)

/-- Column quotient body `quo j p` over `0 = j`, `1 = p`. -/
def quoColBody : PTm 2 := quo (var 0) (var 1)

theorem quoColBody_at (j p : PTm n) : inst2 quoColBody j p = quo j p := by
  simp [quoColBody, inst2]

/-- Frobenius-basis product body `frobTerm p j y(j, x)` over `0 = j`, `1 = ⟨p, x⟩`. -/
def frobColBody (y : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  let yj := Syn.subst ![var 0, sndT (var 1)] y
  frobTerm p (var 0) yj

theorem frobColBody_at (y : PTm 2) (j p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (frobColBody y) j (pairT p x) ≐ frobTerm p j (inst2 y j x) := by
  let px := pairT p x
  have hy : Syn.subst ![j, px] (Syn.subst ![var 0, sndT (var 1)] y) = inst2 y j (sndT px) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst2 (frobColBody y) j px = frobTerm (fstT px) j (inst2 y j (sndT px)) := by
    simp [frobColBody, frobTerm, inst2, hy]
  rw [hrw]
  have ep : Γ ⊢[PRAAx] fstT px ≐ p := fst_pair p x
  have ey : Γ ⊢[PRAAx] inst2 y j (sndT px) ≐ inst2 y j x :=
    congrInst2 y (.eqRefl j) (snd_pair p x)
  exact congrMul (congrAp2 powF (congrAp2 remF (.eqRefl j) ep) ey)
    (congrAp2 powF (congrAp2 quoF (.eqRefl j) ep) (congrMonus (congrAp2 powF ep ey) ey))

/-- **Frobenius-Basis Product Prime-Power Divisibility**:
for every prime `p`, column count `N`, and sequence of evaluation points `y(j, x)`,
`p^{∑_{j < N} quo j p} ∣ ∏_{j < N} frobTerm p j y(j, x)`. -/
theorem frobenius_basis_product_dvd (y : PTm 2) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (N x : PTm n) :
    Γ ⊢[PRAAx] dvd (pw p (ap2 (sumF quoColBody) N p))
      (ap2 (prodF (frobColBody y)) N (pairT p x)) := by
  let P : Fm PTm (n + 1) :=
    dvd (pw (Syn.shift p) (ap2 (sumF quoColBody) (var 0) (Syn.shift p)))
        (ap2 (prodF (frobColBody y)) (var 0) (pairT (Syn.shift p) (Syn.shift x)))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (trivial) ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero]
      have es := sum_zero (Γ := Γ) quoColBody p
      have ep := prod_zero (Γ := Γ) (frobColBody y) (pairT p x)
      have eL : Γ ⊢[PRAAx] pw p (ap2 (sumF quoColBody) zero p) ≐ one :=
        (congrAp2 powF es (.eqRefl p)).eqTrans (pw_zero p)
      exact dvd_congr ep.eqSymm (dvd_congr_left eL.eqSymm (dvd_refl one))
    · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift,
        ConciseIPRA.PTm.subst_zero]
      refine .impI ?_
      let j := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt j (Syn.shift N) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hp' : Δ ⊢[PRAAx] prime (Syn.shift p) := by
        have hs := hp.shift
        have h_eq : (prime p).shift = prime (Syn.shift p) := by
          simp only [Fm.shift, prime, Fm.subst_and, Fm.subst_all, Fm.subst_imp,
            Fm.subst_eq, subst_neg, subst_le, subst_lt, subst_ap2, Syn.subst_var,
            Syn.subst_up_shift, two, one, ConciseIPRA.PTm.subst_succ,
            ConciseIPRA.PTm.subst_zero]
          rfl
        rw [h_eq] at hs
        exact (hs.wk.wk : Δ ⊢[PRAAx] _)
      have es := sum_succ' (Γ := Δ) quoColBody j (Syn.shift p)
      rw [quoColBody_at] at es
      have ep := prod_succ' (Γ := Δ) (frobColBody y) j
        (pairT (Syn.shift p) (Syn.shift x))
      have ef := frobColBody_at (Γ := Δ) y j (Syn.shift p) (Syn.shift x)
      have hL : Δ ⊢[PRAAx] pw (Syn.shift p) (ap2 (sumF quoColBody) (succ j) (Syn.shift p)) ≐
          pw (Syn.shift p) (ap2 (sumF quoColBody) j (Syn.shift p)) * pw (Syn.shift p) (quo j (Syn.shift p)) :=
        (congrAp2 powF es (.eqRefl _)).eqTrans (pw_add _ _ _)
      have hR : Δ ⊢[PRAAx] ap2 (prodF (frobColBody y)) (succ j) (pairT (Syn.shift p) (Syn.shift x)) ≐
          ap2 (prodF (frobColBody y)) j (pairT (Syn.shift p) (Syn.shift x)) *
            frobTerm (Syn.shift p) j (inst2 y j (Syn.shift x)) :=
        ep.eqTrans (congrMul (.eqRefl _) ef)
      have hcol := frobenius_basis_entry_dvd hp' j (inst2 y j (Syn.shift x))
      exact dvd_congr hR.eqSymm (dvd_congr_left hL.eqSymm (dvd_mul_pair ih hcol))
  simp only [P, Fm.subst_eq, subst_ap2, subst_pairT, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at main
  exact main

/-! ## Section 3: Exact Block Formula & Lower Bounds for `∑_{j < N} ⌊j / p⌋` -/

/-- Exact single-block increment: for `1 ≤ p`,
`∑_{j < q * p + p} quo j p ≐ ∑_{j < q * p} quo j p + p * q`. -/
theorem floor_sum_block_step (p q : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] ap2 (sumF quoColBody) (q * p + p) p ≐ ap2 (sumF quoColBody) (q * p) p + p * q := by
  have hps : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  let P : Fm PTm (n + 1) :=
    ap2 (sumF quoColBody) (Syn.shift (q * p) + var 0) (Syn.shift p) ≐
      ap2 (sumF quoColBody) (Syn.shift (q * p)) (Syn.shift p) + var 0 * Syn.shift q
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst p) := by
    refine qfIndUpTo p trivial ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_add, PTm.subst_mul, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      have ez := congrAp2 (Γ := Γ) (sumF quoColBody) (add_zero (q * p)) (.eqRefl p)
      ipra_lc natEq ez
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_add, PTm.subst_mul,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let r := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt r (Syn.shift p) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hps' : Δ ⊢[PRAAx] Syn.shift p ≐ succ (pred (Syn.shift p)) := by
        have hs := hps.shift; simp only [Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_succ, PTm.subst_pred] at hs
        exact (hs.wk.wk : Δ ⊢[PRAAx] _)
      have hadd_s : Δ ⊢[PRAAx] Syn.shift (q * p) + succ r ≐ succ (Syn.shift (q * p) + r) :=
        add_succ _ _
      have es := (congrAp2 (sumF quoColBody) hadd_s (.eqRefl _)).eqTrans
        (sum_succ' quoColBody (Syn.shift (q * p) + r) (Syn.shift p))
      rw [quoColBody_at] at es
      have hq_val : Δ ⊢[PRAAx] quo (Syn.shift (q * p) + r) (Syn.shift p) ≐ Syn.shift q := by
        have hs_qp : Syn.shift (q * p) = Syn.shift q * Syn.shift p := by simp [Syn.shift]
        rw [hs_qp]
        have hdm := Division.div_mod_add_mul (Γ := Δ) (x := r) (k := Syn.shift q) hps'
        have hr0 : Δ ⊢[PRAAx] quo r (Syn.shift p) ≐ zero := by
          have hlt1 : Δ ⊢[PRAAx] lt (quo r (Syn.shift p)) one :=
            Division.quo_lt_of_lt_mul hps' (q := one)
              (lt_congr (.eqRefl r) (Common.mul_one_right (Syn.shift p)).eqSymm Prf.hyp0)
          ipra_cases (zero_or_succ (quo r (Syn.shift p))) as [hz, hs] with [hlt1]
          · exact hz
          · have h1le : _ ⊢[PRAAx] le one (quo r (Syn.shift p)) :=
              le_congr (.eqRefl one) hs.eqSymm (Order.succ_le_succ (zero_le _))
            exact .botE _ (le_lt_absurd _ h1le hlt1)
        have heq_comm : Δ ⊢[PRAAx] Syn.shift q * Syn.shift p + r ≐ r + Syn.shift p * Syn.shift q := by
          ipra_ring
        exact (congrAp2 quoF heq_comm (.eqRefl _)).eqTrans
          (hdm.andE₁.eqTrans ((congrAdd hr0 (.eqRefl _)).eqTrans (zero_add _)))
      ipra_lc natEq es + natEq ih + natEq hq_val
  simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_add, PTm.subst_mul, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main

/-- **Exact Cleared Block Floor-Sum Formula**:
for `1 ≤ p` and all `q`, `2 · ∑_{j < q * p} quo j p ≐ p · q · pred q`. -/
theorem floor_sum_mul_exact (p q : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] two * ap2 (sumF quoColBody) (q * p) p ≐ p * q * pred q := by
  let P : Fm PTm (n + 1) :=
    two * ap2 (sumF quoColBody) (var 0 * Syn.shift p) (Syn.shift p) ≐
      Syn.shift p * var 0 * pred (var 0)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst q) := by
    refine qfIndUpTo q trivial ?_ ?_
    · simp only [P, Fm.subst_eq, PTm.subst_mul, PTm.subst_pred, subst_ap2, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift, two, one, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero]
      have ez : Γ ⊢[PRAAx] zero * p ≐ zero := zero_mul p
      have es := (congrAp2 (sumF quoColBody) ez (.eqRefl p)).eqTrans (sum_zero quoColBody p)
      ipra_lc 2 * natEq es
    · simp only [P, Fm.subst_eq, PTm.subst_mul, PTm.subst_pred, subst_ap2, Syn.subst_var,
        ConciseIPRA.PTm.subst_succ, Syn.repl_zero, subst_repl_shift, two, one,
        ConciseIPRA.PTm.subst_zero]
      refine .impI ?_
      let k := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt k (Syn.shift q) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] two * ap2 (sumF quoColBody) (k * Syn.shift p) (Syn.shift p) ≐
          Syn.shift p * k * pred k := Prf.hyp1
      have hp' : Δ ⊢[PRAAx] le one (Syn.shift p) := by
        have hs := hp.shift; simp only [Fm.shift, subst_le, one,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
        exact (hs.wk.wk : Δ ⊢[PRAAx] _)
      have hstep := floor_sum_block_step (Syn.shift p) k hp'
      have e_mul : Δ ⊢[PRAAx] succ k * Syn.shift p ≐ k * Syn.shift p + Syn.shift p := succ_mul k _
      have e_sum := (congrAp2 (Γ := Δ) (sumF quoColBody) e_mul (.eqRefl _)).eqTrans hstep
      have e_pred : Δ ⊢[PRAAx] pred (succ k) ≐ k := pred_succ k
      dsimp only [k] at ih e_mul e_sum e_pred ⊢
      ipra_cases (zero_or_succ (var 0)) as [hk0, hks] with [ih, e_sum, e_pred]
      · ipra_lc 2 * natEq e_sum + natEq ih - 𝔞 (Syn.shift p) * 𝔞 (succ (var 0)) * natEq e_pred +
          𝔞 (Syn.shift p) * (1 + 𝔞 (pred (var 0)) - 𝔞 (var 0)) * natEq hk0
      · ipra_lc 2 * natEq e_sum + natEq ih - 𝔞 (Syn.shift p) * 𝔞 (succ (var 0)) * natEq e_pred -
          𝔞 (Syn.shift p) * 𝔞 (var 0) * natEq hks
  simp only [P, Fm.subst_eq, PTm.subst_mul, PTm.subst_pred, subst_ap2, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift, two, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] at main
  exact main

/-- Monotonicity of `∑_{j < N} quo j p` in `N`. -/
theorem floor_sum_mono {p a b : PTm n} (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (ap2 (sumF quoColBody) a p) (ap2 (sumF quoColBody) b p) := by
  have he := eq_add_of_le hab
  have h0 : Γ ⊢[PRAAx] le (ap2 (sumF quoColBody) a p) (ap2 (sumF quoColBody) (a + monus b a) p) := by
    let Q : Fm PTm (n + 1) :=
      le (ap2 (sumF quoColBody) (Syn.shift a) (Syn.shift p))
         (ap2 (sumF quoColBody) (Syn.shift a + var 0) (Syn.shift p))
    have mn : Γ ⊢[PRAAx] Q.subst (Syn.inst (monus b a)) := by
      refine qfIndUpTo (monus b a) (le_QF _ _) ?_ ?_
      · simp only [Q, subst_le, subst_ap2, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift]
        ipra_rw [add_zero a]
        ipra_le 0
      · simp only [Q, subst_le, subst_ap2, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
          Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift (monus b a)) :: Q :: Γ.map Fm.shift
        change Δ ⊢[PRAAx] _
        have ih : Δ ⊢[PRAAx] Q := Prf.hyp1
        dsimp only [Q] at ih
        have es := (congrAp2 (Γ := Δ) (sumF quoColBody) (add_succ (Syn.shift a) (var 0)) (.eqRefl _)).eqTrans
          (sum_succ' quoColBody (Syn.shift a + var 0) (Syn.shift p))
        ipra_le sl ih + 𝔞 (inst2 quoColBody (Syn.shift a + var 0) (Syn.shift p)) with -natEq es
    simp only [Q, subst_le, subst_ap2, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] at mn
    exact mn
  exact le_congr (.eqRefl _) (congrAp2 (sumF quoColBody) he.eqSymm (.eqRefl p)) h0

/-- **Cleared Quadratic Lower Bound on `∑_{j < N} ⌊j / p⌋`**:
for `1 ≤ p` and all `N`, with `q = quo N p`, `p · q · pred q ≤ 2 · ∑_{j < N} quo j p`. -/
theorem floor_sum_lower_bound (p N : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let q := quo N p
    Γ ⊢[PRAAx] le (p * q * pred q) (two * ap2 (sumF quoColBody) N p) := by
  intro q
  have hps : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  have hqp_le : Γ ⊢[PRAAx] le (q * p) N := Division.quo_mul_le (x := N) hps
  have hex := floor_sum_mul_exact p q hp
  have hmono := mul_le_mul_left two (floor_sum_mono (p := p) hqp_le)
  ipra_le sl hmono with natEq hex

/-- **Combined Block Frobenius-Basis Prime-Power Divisibility**:
for every prime `p` and block count `q`,
`p^{p · quo (q * pred q) 2} ∣ ∏_{j < q * p} frobTerm p j y(j, x)`. -/
theorem frobenius_product_dvd_block (y : PTm 2) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (q x : PTm n) :
    Γ ⊢[PRAAx] dvd (pw p (p * quo (q * pred q) two))
      (ap2 (prodF (frobColBody y)) (q * p) (pairT p x)) := by
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp.andE₁
  have hex := floor_sum_mul_exact p q hp1
  have hle : Γ ⊢[PRAAx] le (p * quo (q * pred q) two) (ap2 (sumF quoColBody) (q * p) p) := by
    have h2pos : Γ ⊢[PRAAx] two ≐ succ one := .eqRefl two
    have hq_le := Division.quo_mul_le (Γ := Γ) (x := q * pred q) h2pos
    have h2le : Γ ⊢[PRAAx] le (two * (p * quo (q * pred q) two))
        (two * ap2 (sumF quoColBody) (q * p) p) := by
      ipra_le 𝔞 p * sl hq_le with natEq hex
    ipra_cases (lt_or_le (ap2 (sumF quoColBody) (q * p) p) (p * quo (q * pred q) two))
      as [hlt, hge] with [h2le]
    · let Δlt : List (Fm PTm n) := lt (ap2 (sumF quoColBody) (q * p) p) (p * quo (q * pred q) two) :: Γ
      have h2lt : Δlt ⊢[PRAAx] lt (two * ap2 (sumF quoColBody) (q * p) p) (two * (p * quo (q * pred q) two)) := by
        ipra_le sl (mul_le_mul_left two hlt) + 1
      exact .botE _ (le_lt_absurd _ h2le h2lt)
    · exact hge
  exact dvd_trans_all (Common.pw_dvd_of_le p hle) (frobenius_basis_product_dvd y hp (q * p) x)

end LeanProofs.IPRA.Algebra.VandermondeFrobeniusDivisibility
