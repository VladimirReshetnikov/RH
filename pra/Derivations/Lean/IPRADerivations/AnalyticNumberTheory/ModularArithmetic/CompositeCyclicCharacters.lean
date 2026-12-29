import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrincipalUnitLog
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveLogAlgebra
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueReflection
import IPRADerivations.Core.InductTactics

/-! # Composite cyclic character algebra, power laws, and reflection at `-1`

Provides algebraic combinators on binary additive character tags `F : PTm 2`:

1. `quotientCharTag F d`: reduce outputs modulo any divisor `d ∣ R`.
2. `scaleCharTag F c R`: multiply outputs by a natural scalar `c` modulo `R`.
3. `addCharTag F₁ F₂ R`: sum two characters modulo `R` (CRT combination).

Also proves general power, inverse, and `-1` evaluation laws inside `Prf PRAAx`:
- `char_pow`, `primePowerChar_pow`
- `char_inv_sum_zero`, `char_neg_one_twice_zero`, `char_neg_one_eq_zero_of_coprime_two`
- `primePowerChar_neg_one` (for **every** prime `p`, both odd `p ≥ 3` and `p = 2`!)

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Divisor quotienting of binary character tags
-- ============================================================================

/-- Reduce the output of a binary character tag `F : PTm 2` modulo `d : PTm 1`. -/
def quotientCharTag (F : PTm 2) (d : PTm 1) : PTm 2 :=
  rem (inst2 F (var 0) (var 1)) (inst1 d (var 1))

theorem quotientCharTag_at (F : PTm 2) (d u : PTm 1) :
    inst2 (quotientCharTag F d) u (var 0) = rem (inst2 F u (var 0)) d := by
  change Syn.subst ![u, var 0] (quotientCharTag F d) = _
  simp only [quotientCharTag, rem, subst_ap2, subst_inst2, subst_inst1,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

theorem quotientCharTag_one {F : PTm 2} {d y : PTm n}
    (h1 : Γ ⊢[PRAAx] inst2 F one y ≐ zero) :
    Γ ⊢[PRAAx] rem (inst2 F one y) d ≐ zero :=
  (rem_of_eq h1).eqTrans (rem_zero d)

theorem quotientCharTag_lt {F : PTm 2} {d u y : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (rem (inst2 F u y) d) d :=
  (div_mod_at (x := inst2 F u y) (Common.pos_of_one_le hd)).andE₂

theorem quotientCharTag_congr {F : PTm 2} {d u v y : PTm n}
    (h : Γ ⊢[PRAAx] inst2 F u y ≐ inst2 F v y) :
    Γ ⊢[PRAAx] rem (inst2 F u y) d ≐ rem (inst2 F v y) d :=
  rem_of_eq h

theorem quotientCharTag_add {F : PTm 2} {R d u v y : PTm n}
    (hdvd : Γ ⊢[PRAAx] dvd d R)
    (hadd : Γ ⊢[PRAAx] inst2 F (u * v) y ≐ rem (inst2 F u y + inst2 F v y) R) :
    Γ ⊢[PRAAx] rem (inst2 F (u * v) y) d ≐ rem (rem (inst2 F u y) d + rem (inst2 F v y) d) d :=
  (rem_of_eq hadd).eqTrans
    ((rem_rem_of_dvd hdvd).eqTrans
      (Division.rem_add_congr_all
        (rem_rem_of_dvd (x := inst2 F u y) (dvd_refl d)).eqSymm
        (rem_rem_of_dvd (x := inst2 F v y) (dvd_refl d)).eqSymm))

-- ============================================================================
-- Section 2: Scalar multiplication of binary character tags
-- ============================================================================

/-- Scale the output of a binary character tag `F : PTm 2` by `c` modulo `R`. -/
def scaleCharTag (F : PTm 2) (c R : PTm 1) : PTm 2 :=
  rem (inst1 c (var 1) * inst2 F (var 0) (var 1)) (inst1 R (var 1))

theorem scaleCharTag_at (F : PTm 2) (c R u : PTm 1) :
    inst2 (scaleCharTag F c R) u (var 0) = rem (c * inst2 F u (var 0)) R := by
  change Syn.subst ![u, var 0] (scaleCharTag F c R) = _
  simp only [scaleCharTag, rem, subst_ap2, PTm.subst_mul, subst_inst2, subst_inst1,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

theorem scaleCharTag_one {F : PTm 2} {c R y : PTm n}
    (h1 : Γ ⊢[PRAAx] inst2 F one y ≐ zero) :
    Γ ⊢[PRAAx] rem (c * inst2 F one y) R ≐ zero :=
  (rem_of_eq ((congrMul (.eqRefl c) h1).eqTrans (mul_zero c))).eqTrans (rem_zero R)

theorem scaleCharTag_lt {F : PTm 2} {c R u y : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] lt (rem (c * inst2 F u y) R) R :=
  (div_mod_at (x := c * inst2 F u y) (Common.pos_of_one_le hR)).andE₂

theorem scaleCharTag_congr {F : PTm 2} {c R u v y : PTm n}
    (h : Γ ⊢[PRAAx] inst2 F u y ≐ inst2 F v y) :
    Γ ⊢[PRAAx] rem (c * inst2 F u y) R ≐ rem (c * inst2 F v y) R :=
  rem_of_eq (congrMul (.eqRefl c) h)

theorem scaleCharTag_add {F : PTm 2} {c R u v y : PTm n}
    (hadd : Γ ⊢[PRAAx] inst2 F (u * v) y ≐ rem (inst2 F u y + inst2 F v y) R) :
    Γ ⊢[PRAAx] rem (c * inst2 F (u * v) y) R ≐
      rem (rem (c * inst2 F u y) R + rem (c * inst2 F v y) R) R := by
  let Fu := inst2 F u y
  let Fv := inst2 F v y
  have h1 : Γ ⊢[PRAAx] rem (c * inst2 F (u * v) y) R ≐ rem (c * rem (Fu + Fv) R) R :=
    rem_of_eq (congrMul (.eqRefl c) hadd)
  have h2 : Γ ⊢[PRAAx] rem (c * rem (Fu + Fv) R) R ≐ rem (c * (Fu + Fv)) R :=
    Division.rem_mul_congr_all (.eqRefl (rem c R)) (rem_rem_of_dvd (x := Fu + Fv) (dvd_refl R))
  have h3 : Γ ⊢[PRAAx] rem (c * (Fu + Fv)) R ≐ rem (c * Fu + c * Fv) R :=
    rem_of_eq (mul_add c Fu Fv)
  have h4 : Γ ⊢[PRAAx] rem (c * Fu + c * Fv) R ≐ rem (rem (c * Fu) R + rem (c * Fv) R) R :=
    Division.rem_add_congr_all
      (rem_rem_of_dvd (x := c * Fu) (dvd_refl R)).eqSymm
      (rem_rem_of_dvd (x := c * Fv) (dvd_refl R)).eqSymm
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4))

-- ============================================================================
-- Section 3: Sum / CRT combination of two binary character tags
-- ============================================================================

/-- Pointwise sum modulo `R` of two binary character tags `F₁, F₂ : PTm 2`. -/
def addCharTag (F₁ F₂ : PTm 2) (R : PTm 1) : PTm 2 :=
  rem (inst2 F₁ (var 0) (var 1) + inst2 F₂ (var 0) (var 1)) (inst1 R (var 1))

theorem addCharTag_at (F₁ F₂ : PTm 2) (R u : PTm 1) :
    inst2 (addCharTag F₁ F₂ R) u (var 0) = rem (inst2 F₁ u (var 0) + inst2 F₂ u (var 0)) R := by
  change Syn.subst ![u, var 0] (addCharTag F₁ F₂ R) = _
  simp only [addCharTag, rem, subst_ap2, PTm.subst_add, subst_inst2, subst_inst1,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

theorem addCharTag_one {F₁ F₂ : PTm 2} {R y : PTm n}
    (h1 : Γ ⊢[PRAAx] inst2 F₁ one y ≐ zero)
    (h2 : Γ ⊢[PRAAx] inst2 F₂ one y ≐ zero) :
    Γ ⊢[PRAAx] rem (inst2 F₁ one y + inst2 F₂ one y) R ≐ zero :=
  (rem_of_eq ((congrAdd h1 h2).eqTrans (add_zero zero))).eqTrans (rem_zero R)

theorem addCharTag_lt {F₁ F₂ : PTm 2} {R u y : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] lt (rem (inst2 F₁ u y + inst2 F₂ u y) R) R :=
  (div_mod_at (x := inst2 F₁ u y + inst2 F₂ u y) (Common.pos_of_one_le hR)).andE₂

theorem addCharTag_congr {F₁ F₂ : PTm 2} {R u v y : PTm n}
    (h1 : Γ ⊢[PRAAx] inst2 F₁ u y ≐ inst2 F₁ v y)
    (h2 : Γ ⊢[PRAAx] inst2 F₂ u y ≐ inst2 F₂ v y) :
    Γ ⊢[PRAAx] rem (inst2 F₁ u y + inst2 F₂ u y) R ≐ rem (inst2 F₁ v y + inst2 F₂ v y) R :=
  rem_of_eq (congrAdd h1 h2)

theorem addCharTag_add {F₁ F₂ : PTm 2} {R u v y : PTm n}
    (h1 : Γ ⊢[PRAAx] inst2 F₁ (u * v) y ≐ rem (inst2 F₁ u y + inst2 F₁ v y) R)
    (h2 : Γ ⊢[PRAAx] inst2 F₂ (u * v) y ≐ rem (inst2 F₂ u y + inst2 F₂ v y) R) :
    Γ ⊢[PRAAx] rem (inst2 F₁ (u * v) y + inst2 F₂ (u * v) y) R ≐
      rem (rem (inst2 F₁ u y + inst2 F₂ u y) R + rem (inst2 F₁ v y + inst2 F₂ v y) R) R := by
  let a₁ := inst2 F₁ u y; let b₁ := inst2 F₁ v y
  let a₂ := inst2 F₂ u y; let b₂ := inst2 F₂ v y
  have s1 : Γ ⊢[PRAAx] rem (inst2 F₁ (u * v) y + inst2 F₂ (u * v) y) R ≐
      rem (rem (a₁ + b₁) R + rem (a₂ + b₂) R) R := rem_of_eq (congrAdd h1 h2)
  have s2 : Γ ⊢[PRAAx] rem (rem (a₁ + b₁) R + rem (a₂ + b₂) R) R ≐
      rem ((a₁ + b₁) + (a₂ + b₂)) R :=
    Division.rem_add_congr_all
      (rem_rem_of_dvd (x := a₁ + b₁) (dvd_refl R))
      (rem_rem_of_dvd (x := a₂ + b₂) (dvd_refl R))
  have s3 : Γ ⊢[PRAAx] rem ((a₁ + b₁) + (a₂ + b₂)) R ≐ rem ((a₁ + a₂) + (b₁ + b₂)) R :=
    rem_of_eq (by ipra_ring)
  have s4 : Γ ⊢[PRAAx] rem ((a₁ + a₂) + (b₁ + b₂)) R ≐
      rem (rem (a₁ + a₂) R + rem (b₁ + b₂) R) R :=
    Division.rem_add_congr_all
      (rem_rem_of_dvd (x := a₁ + a₂) (dvd_refl R)).eqSymm
      (rem_rem_of_dvd (x := b₁ + b₂) (dvd_refl R)).eqSymm
  exact s1.eqTrans (s2.eqTrans (s3.eqTrans s4))

-- ============================================================================
-- Section 4: Power, inverse, and `-1` evaluation laws
-- ============================================================================

/-- General power law for a binary additive character `F` on units coprime to `r`. -/
theorem char_pow (F : PTm 2) {r R u y : PTm n} (m : PTm n)
    (hu : Γ ⊢[PRAAx] gcd r u ≐ one)
    (h1 : Γ ⊢[PRAAx] inst2 F one y ≐ zero)
    (hstep : Γ ⊢[PRAAx] Fm.all ((gcd (Syn.shift r) (var 0) ≐ one) ⟶
      inst2 F (Syn.shift u * var 0) (Syn.shift y) ≐
        rem (Syn.shift (inst2 F u y) + inst2 F (var 0) (Syn.shift y)) (Syn.shift R))) :
    Γ ⊢[PRAAx] inst2 F (pw u m) y ≐ rem (m * inst2 F u y) R := by
  let P : Fm PTm (n + 1) :=
    inst2 F (pw (Syn.shift u) (var 0)) (Syn.shift y) ≐
      rem (var 0 * Syn.shift (inst2 F u y)) (Syn.shift R)
  ipra_qfind_at m with P [P, subst_inst2, pw, rem, subst_ap2, PTm.subst_mul, PTm.subst_num]
  · exact (congrInst2 F (pw_zero u) (.eqRefl y)).eqTrans
      (h1.eqTrans ((rem_zero R).eqSymm.eqTrans (rem_of_eq (zero_mul _).eqSymm)))
  · let Δ := P :: Γ.map Fm.shift
    have hu' : Δ ⊢[PRAAx] gcd (Syn.shift r) (Syn.shift u) ≐ one :=
      Prf.wk (by simpa only [Syn.shift, Fm.shift, Fm.subst_eq, Gcd.subst_gcd, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.shift hu)
    have hcop_pow : Δ ⊢[PRAAx] gcd (Syn.shift r) (pw (Syn.shift u) (var 0)) ≐ one :=
      DiophantineNumberTheory.Coprime.coprime_pow_right hu' (var 0)
    have hmul : Δ ⊢[PRAAx]
        inst2 F (Syn.shift u * pw (Syn.shift u) (var 0)) (Syn.shift y) ≐
          rem (Syn.shift (inst2 F u y) + inst2 F (pw (Syn.shift u) (var 0)) (Syn.shift y))
            (Syn.shift R) := by
      have hsh := Prf.wk (ψ := P) (Prf.shift hstep)
      have he := Prf.allE (pw (Syn.shift u) (var 0)) (by
        simpa only [Syn.shift, Fm.shift, Fm.subst_all] using hsh)
      have hinst' : Δ ⊢[PRAAx]
          (gcd (Syn.shift r) (pw (Syn.shift u) (var 0)) ≐ one) ⟶
          inst2 F (Syn.shift u * pw (Syn.shift u) (var 0)) (Syn.shift y) ≐
            rem (Syn.shift (inst2 F u y) + inst2 F (pw (Syn.shift u) (var 0)) (Syn.shift y))
              (Syn.shift R) := by
        simpa only [Syn.shift, Fm.shift, Fm.subst_imp, Fm.subst_eq, Gcd.subst_gcd,
          PTm.subst_mul, PTm.subst_add, subst_inst2, rem, subst_ap2, one,
          Syn.subst_subst, Syn.subst_var, Syn.inst, Syn.up, Function.comp_apply,
          Fin.cases_zero, Fin.cases_succ, ConciseIPRA.PTm.subst_succ,
          ConciseIPRA.PTm.subst_zero] using he
      exact hinst'.impE hcop_pow
    have hpw_eq : Δ ⊢[PRAAx] pw (Syn.shift u) (succ (var 0)) ≐ Syn.shift u * pw (Syn.shift u) (var 0) :=
      (pw_succ (Syn.shift u) (var 0)).eqTrans (mul_comm _ _)
    let Fu := Syn.shift (inst2 F u y)
    let Rm := Syn.shift R
    have hrem : Δ ⊢[PRAAx]
        rem (Fu + inst2 F (pw (Syn.shift u) (var 0)) (Syn.shift y)) Rm ≐
          rem (succ (var 0) * Fu) Rm :=
      (rem_of_eq (congrAdd (.eqRefl Fu) Prf.hyp0)).eqTrans
        ((Division.rem_add_congr_all
          (.eqRefl (rem Fu Rm))
          (rem_rem_of_dvd (x := var 0 * Fu) (dvd_refl Rm))).eqTrans
          (rem_of_eq (by ipra_ring)))
    exact (congrInst2 F hpw_eq (.eqRefl _)).eqTrans (hmul.eqTrans hrem)

/-- Power law for `primePowerChar p s` on every unit coprime to `primePowerModulus p s`. -/
theorem primePowerChar_pow {p s u : PTm n} (m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] gcd (primePowerModulus p s) u ≐ one) :
    Γ ⊢[PRAAx] primePowerChar p s (pw u m) ≐ rem (m * primePowerChar p s u) (pw p s) := by
  let P : Fm PTm (n + 1) :=
    primePowerChar (Syn.shift p) (Syn.shift s) (pw (Syn.shift u) (var 0)) ≐
      rem (var 0 * primePowerChar (Syn.shift p) (Syn.shift s) (Syn.shift u))
        (pw (Syn.shift p) (Syn.shift s))
  ipra_qfind_at m with P [P, subst_primePowerChar, pw, rem, subst_ap2, PTm.subst_mul, PTm.subst_num]
  · exact (primePowerChar_congr_rem (rem_of_eq (pw_zero u))).eqTrans
      ((primePowerChar_one hp).eqTrans
        ((rem_zero (pw p s)).eqSymm.eqTrans (rem_of_eq (zero_mul _).eqSymm)))
  · let Δ := P :: Γ.map Fm.shift
    have hp' : Δ ⊢[PRAAx] prime (Syn.shift p) :=
      Prf.wk (by simpa only [Syn.shift, Fm.shift, Fermat.subst_prime] using Prf.shift hp)
    have hu' : Δ ⊢[PRAAx] gcd (primePowerModulus (Syn.shift p) (Syn.shift s)) (Syn.shift u) ≐ one :=
      Prf.wk (by simpa only [Syn.shift, Fm.shift, Fm.subst_eq, Gcd.subst_gcd, primePowerModulus,
        Foundations.GuardedTotalization.sel, subst_eqb, pw, subst_ap2, PTm.subst_add, PTm.subst_mul,
        two, one, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        using Prf.shift hu)
    have hpow_cop := DiophantineNumberTheory.Coprime.coprime_pow_right hu' (var 0)
    have hpw_eq : Δ ⊢[PRAAx] pw (Syn.shift u) (succ (var 0)) ≐
        Syn.shift u * pw (Syn.shift u) (var 0) :=
      (pw_succ (Syn.shift u) (var 0)).eqTrans (mul_comm _ _)
    let Fu := primePowerChar (Syn.shift p) (Syn.shift s) (Syn.shift u)
    let Rm := pw (Syn.shift p) (Syn.shift s)
    exact (primePowerChar_congr_rem (rem_of_eq hpw_eq)).eqTrans
      ((primePowerChar_mul hp' hu' hpow_cop).eqTrans
        ((rem_of_eq (congrAdd (.eqRefl Fu) Prf.hyp0)).eqTrans
          ((Division.rem_add_congr_all
            (.eqRefl (rem Fu Rm))
            (rem_rem_of_dvd (x := var 0 * Fu) (dvd_refl Rm))).eqTrans
            (rem_of_eq (by ipra_ring)))))

/-- If `u * v` is mapped to `0` by an additive character, then `F(u) + F(v) ≡ 0 (mod R)`. -/
theorem char_inv_sum_zero {F : PTm 2} {R u v y : PTm n}
    (h1 : Γ ⊢[PRAAx] inst2 F one y ≐ zero)
    (huv : Γ ⊢[PRAAx] inst2 F (u * v) y ≐ inst2 F one y)
    (hadd : Γ ⊢[PRAAx] inst2 F (u * v) y ≐ rem (inst2 F u y + inst2 F v y) R) :
    Γ ⊢[PRAAx] rem (inst2 F u y + inst2 F v y) R ≐ zero :=
  hadd.eqSymm.eqTrans (huv.eqTrans h1)

/-- If `u^2` is mapped to `0` by an additive character, then `2 * F(u) ≡ 0 (mod R)`. -/
theorem char_neg_one_twice_zero {F : PTm 2} {R u y : PTm n}
    (h1 : Γ ⊢[PRAAx] inst2 F one y ≐ zero)
    (hsq : Γ ⊢[PRAAx] inst2 F (u * u) y ≐ inst2 F one y)
    (hadd : Γ ⊢[PRAAx] inst2 F (u * u) y ≐ rem (inst2 F u y + inst2 F u y) R) :
    Γ ⊢[PRAAx] rem (two * inst2 F u y) R ≐ zero :=
  (rem_of_eq (by ipra_ring : _ ⊢[PRAAx] two * inst2 F u y ≐ inst2 F u y + inst2 F u y)).eqTrans
    (char_inv_sum_zero h1 hsq hadd)

/-- If `gcd R 2 = 1`, `u^2` maps to `0`, and `F(u) < R`, then `F(u) = 0`. -/
theorem char_neg_one_eq_zero_of_coprime_two {F : PTm 2} {R u y : PTm n}
    (hR : Γ ⊢[PRAAx] le one R)
    (hcop : Γ ⊢[PRAAx] gcd R two ≐ one)
    (hlt : Γ ⊢[PRAAx] lt (inst2 F u y) R)
    (h1 : Γ ⊢[PRAAx] inst2 F one y ≐ zero)
    (hsq : Γ ⊢[PRAAx] inst2 F (u * u) y ≐ inst2 F one y)
    (hadd : Γ ⊢[PRAAx] inst2 F (u * u) y ≐ rem (inst2 F u y + inst2 F u y) R) :
    Γ ⊢[PRAAx] inst2 F u y ≐ zero := by
  have h2dvd : Γ ⊢[PRAAx] dvd R (two * inst2 F u y) := char_neg_one_twice_zero h1 hsq hadd
  have hdvd : Γ ⊢[PRAAx] dvd R (inst2 F u y) := Gcd.gauss hcop h2dvd
  have hrem0 : Γ ⊢[PRAAx] rem (inst2 F u y) R ≐ zero := hdvd
  exact (Division.div_mod_of_lt (Common.pos_of_one_le hR) hlt).andE₂.eqSymm.eqTrans hrem0

private theorem rem_neg_one_sq_any {M : PTm n} (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] rem (monus M one * monus M one) M ≐ rem one M := by
  let a := monus M one
  refine .orE (eq_or_ne M one) ?_ ?_
  · have hM1 : ((M ≐ one) :: Γ) ⊢[PRAAx] M ≐ one := Prf.hyp0
    have hrem1 : ∀ t : PTm (n), ((M ≐ one) :: Γ) ⊢[PRAAx] rem t one ≐ zero := fun t =>
      le_antisymm
        (Common.le_of_lt_succ (div_mod_at (x := t) (Common.succ_pos zero)).andE₂)
        (zero_le _)
    exact (congrAp2 remF (.eqRefl (a * a)) hM1).eqTrans
      ((hrem1 (a * a)).eqTrans ((hrem1 one).eqSymm.eqTrans
        (congrAp2 remF (.eqRefl one) hM1.eqSymm)))
  · let Δ := neg (M ≐ one) :: Γ
    have hsplit : Δ ⊢[PRAAx] M ≐ one + a := eq_add_of_le hM.wk
    have ha_pos : Δ ⊢[PRAAx] le one a := by
      refine .orE (zero_or_succ a) ?_ ?_
      · exact .botE _ (Prf.hyp0.wk.impE
          (hsplit.wk.eqTrans ((congrAdd (.eqRefl one) Prf.hyp0).eqTrans (add_zero one))))
      · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred a))
    have hab : Δ ⊢[PRAAx] a ≐ one + monus a one := eq_add_of_le ha_pos
    have hmul : Δ ⊢[PRAAx] a * a ≐ one + M * monus a one := by
      ipra_lc [a] -𝔞 a * natEq hsplit + 𝔞 M * natEq hab + natEq hsplit
    exact (rem_of_eq hmul).eqTrans (Division.rem_add_mul one M (monus a one))

/-- Every `primePowerChar p s` (for odd primes `p ≥ 3` AND `p = 2`) vanishes at `-1 mod primePowerModulus p s`. -/
theorem primePowerChar_neg_one {p s : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] primePowerChar p s (monus (primePowerModulus p s) one) ≐ zero := by
  refine .orE (eq_or_ne p two) ?_ ?_
  · -- Case p = 2: M = 4 * 2^s, -1 mod 4 = 3, dyadicSignFlip s (-1) = (-1)^2 ≡ 1 (mod M)
    let Δ := (p ≐ two) :: Γ
    have hp2 : Δ ⊢[PRAAx] p ≐ two := Prf.hyp0
    let M := (two * two) * pw two s
    let u := monus M one
    have hmod : Δ ⊢[PRAAx] primePowerModulus p s ≐ M := primePowerModulus_of_eq_two hp2
    have hR1 : Δ ⊢[PRAAx] le one (pw two s) := pw_one_le Common.one_le_two s
    have hRpos : Δ ⊢[PRAAx] pw two s ≐ succ (pred (pw two s)) := Common.pos_of_one_le hR1
    have hM1 : Δ ⊢[PRAAx] le one M :=
      Common.one_le_mul (two * two) (pw two s) (by ipra_le!) hR1
    have hu_split : Δ ⊢[PRAAx] u ≐ num 3 + (two * two) * pred (pw two s) := by
      have hsub : Δ ⊢[PRAAx] M ≐ one + u := eq_add_of_le hM1
      have hM_eq : Δ ⊢[PRAAx] M ≐ one + (num 3 + (two * two) * pred (pw two s)) :=
        (congrMul (.eqRefl (two * two)) hRpos).eqTrans (by ipra_ring)
      have heq : Δ ⊢[PRAAx] one + u ≐ one + (num 3 + (two * two) * pred (pw two s)) :=
        hsub.eqSymm.eqTrans hM_eq
      ipra_lc natEq heq
    have hrem3 : Δ ⊢[PRAAx] rem (num 3) (two * two) ≐ num 3 :=
      (Division.div_mod_of_lt (Common.pos_of_one_le (by ipra_le!)) (by ipra_le!)).andE₂
    have hrem4 : Δ ⊢[PRAAx] rem u (two * two) ≐ num 3 :=
      (rem_of_eq hu_split).eqTrans
        ((Division.rem_add_mul (num 3) (two * two) (pred (pw two s))).eqTrans hrem3)
    have hquo3 : Δ ⊢[PRAAx] quo (num 3) two ≐ one :=
      le_antisymm
        (Common.le_of_lt_succ (Division.quo_lt_of_lt_mul (Common.succ_pos one) (by ipra_le!)))
        (Division.le_quo_of_mul_le (Common.succ_pos one) (by ipra_le!))
    have hquo2 : Δ ⊢[PRAAx] quo (rem u (two * two)) two ≐ one :=
      (congrAp2 quoF hrem4 (.eqRefl two)).eqTrans hquo3
    have hflip_u : Δ ⊢[PRAAx] dyadicSignFlip s u ≐ u * u := by
      unfold dyadicSignFlip
      exact (congrMul (.eqRefl u) ((congrAp2 powF hquo2 (.eqRefl u)).eqTrans (pw_one u)))
    have hflip_rem : Δ ⊢[PRAAx] rem (dyadicSignFlip s u) M ≐ rem (dyadicSignFlip s one) M := by
      have hflip_one : Δ ⊢[PRAAx] dyadicSignFlip s one ≐ one := by
        unfold dyadicSignFlip
        have hr1 : Δ ⊢[PRAAx] rem one (two * two) ≐ one :=
          (Division.div_mod_of_lt (Common.pos_of_one_le (by ipra_le!)) (by ipra_le!)).andE₂
        have hq10 : Δ ⊢[PRAAx] quo one two ≐ zero :=
          (Division.div_mod_of_lt (Common.succ_pos one) (by ipra_le!)).andE₁
        have hq1 : Δ ⊢[PRAAx] quo (rem one (two * two)) two ≐ zero :=
          (congrAp2 quoF hr1 (.eqRefl two)).eqTrans hq10
        exact (congrMul (.eqRefl one) ((congrAp2 powF hq1 (.eqRefl u)).eqTrans (pw_zero u))).eqTrans
          (one_mul one)
      exact (rem_of_eq hflip_u).eqTrans ((rem_neg_one_sq_any hM1).eqTrans (rem_of_eq hflip_one.eqSymm))
    have hdyad : Δ ⊢[PRAAx] dyadicPowerChar s u ≐ zero := by
      have hlog : Δ ⊢[PRAAx]
          principalSubgroupLog (two * two) (pw two s) (num 5) (dyadicSignFlip s u) ≐
          principalSubgroupLog (two * two) (pw two s) (num 5) (dyadicSignFlip s one) :=
        principalSubgroupLog_congr_rem hflip_rem
      have hdyad_eq : Δ ⊢[PRAAx] dyadicPowerChar s u ≐ dyadicPowerChar s one :=
        rem_of_eq hlog
      have hone_dyad : Δ ⊢[PRAAx] dyadicPowerChar s one ≐ zero :=
        (primePowerChar_of_eq_two hp2).eqSymm.eqTrans (primePowerChar_one hp.wk)
      exact hdyad_eq.eqTrans hone_dyad
    exact (primePowerChar_congr_rem (p := p) (s := s) (rem_of_eq (congrMonus hmod (.eqRefl one)))).eqTrans
      ((primePowerChar_of_eq_two hp2).eqTrans hdyad)
  · -- Case p ≠ 2: gcd(p^s, 2) = 1 and (-1)^2 ≡ 1 (mod M)
    let Δ := neg (p ≐ two) :: Γ
    have hne : Δ ⊢[PRAAx] neg (p ≐ two) := Prf.hyp0
    have h3 : Δ ⊢[PRAAx] le (num 3) p := OddPrimePowerGenerator.three_le_of_prime_ne_two hp.wk hne
    let M := primePowerModulus p s
    let u := monus M one
    have hM1 : Δ ⊢[PRAAx] le one M := primePowerModulus_one_le hp.wk
    have hMpos : Δ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le hM1
    have hR1 : Δ ⊢[PRAAx] le one (pw p s) := pw_one_le (le_trans Common.one_le_two hp.andE₁.wk) s
    have hcop_p2 : Δ ⊢[PRAAx] gcd p two ≐ one := by
      refine gcd_prime hp.wk (.impI ?_)
      have hle : (dvd p two :: Δ) ⊢[PRAAx] le p two :=
        DiophantineNumberTheory.Coprime.dvd_le'
          (Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁.wk.wk))
          Prf.hyp0 (Common.succ_pos one)
      have hlt : (dvd p two :: Δ) ⊢[PRAAx] lt two p := h3.wk
      exact lt_irrefl two _ (le_trans hlt hle)
    have hcop_R2 : Δ ⊢[PRAAx] gcd (pw p s) two ≐ one :=
      DiophantineNumberTheory.Coprime.coprime_pow_left hcop_p2 s
    have hu_cop : Δ ⊢[PRAAx] gcd M u ≐ one :=
      Gcd.coprime_symm (minus_one_unit M hMpos)
    have hsq : Δ ⊢[PRAAx] primePowerChar p s (u * u) ≐ primePowerChar p s one :=
      primePowerChar_congr_rem (rem_neg_one_sq_any hM1)
    have hadd : Δ ⊢[PRAAx] primePowerChar p s (u * u) ≐
        rem (primePowerChar p s u + primePowerChar p s u) (pw p s) :=
      primePowerChar_mul hp.wk hu_cop hu_cop
    have h2dvd : Δ ⊢[PRAAx] dvd (pw p s) (two * primePowerChar p s u) :=
      (rem_of_eq (by ipra_ring : _ ⊢[PRAAx]
        two * primePowerChar p s u ≐ primePowerChar p s u + primePowerChar p s u)).eqTrans
        (hadd.eqSymm.eqTrans (hsq.eqTrans (primePowerChar_one hp.wk)))
    have hdvd : Δ ⊢[PRAAx] dvd (pw p s) (primePowerChar p s u) := Gcd.gauss hcop_R2 h2dvd
    have hlt : Δ ⊢[PRAAx] lt (primePowerChar p s u) (pw p s) := primePowerChar_lt hp.wk
    exact (Division.div_mod_of_lt (Common.pos_of_one_le hR1) hlt).andE₂.eqSymm.eqTrans hdvd

#print axioms quotientCharTag_at
#print axioms quotientCharTag_one
#print axioms quotientCharTag_lt
#print axioms quotientCharTag_congr
#print axioms quotientCharTag_add
#print axioms scaleCharTag_at
#print axioms scaleCharTag_one
#print axioms scaleCharTag_lt
#print axioms scaleCharTag_congr
#print axioms scaleCharTag_add
#print axioms addCharTag_at
#print axioms addCharTag_one
#print axioms addCharTag_lt
#print axioms addCharTag_congr
#print axioms addCharTag_add
#print axioms char_pow
#print axioms primePowerChar_pow
#print axioms char_inv_sum_zero
#print axioms char_neg_one_twice_zero
#print axioms char_neg_one_eq_zero_of_coprime_two
#print axioms primePowerChar_neg_one

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
