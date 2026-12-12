import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerDivisorUniform

/-!
# Residues along perfect powers (`riemann_ipra_prime_criteria_2026-11-20`, `thm:powerdivisor`, progression rows)

Packet: `analytic-number-theory/riemann_ipra_prime_criteria_2026-11-20`, `new-growth.tex`, proof of Theorem
`thm:powerdivisor`: "For residues, a summand `d^h m ≡ b (mod q)` with reduced `b` forces `(d,q) = 1`. For such `d`, find
the unique representative `b_d` with `d^h b_d ≡ b (mod q)` … Multiplication by `d^h` is a permutation, and `b_d` is again
reduced."

For a modulus `q ≥ 2` and a unit `D` (`gcd(D, q) = 1`):

* `inv` is the Bezout inverse of `D` modulo `q`, chosen by the indicator of the first Bezout identity (the two
  identities cannot hold together), and `inv_spec`: `D · inv ≡ 1`;
* `res D b = (inv · b) mod q` (`b_d` for `D = d^h`), `res_spec`: `D · b_d ≡ b`, `res_unique`: `D x ≡ b`, `x < q` give
  `x = b_d`, `res_cop`: `b_d` is reduced;
* `cop_pw`: `gcd(d, q) = 1` gives `gcd(d^h, q) = 1`, and `cop_of_sol`: `D m ≡ b` with `b` reduced forces `gcd(D, q) = 1`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (N_pos cop_mul cop_of_mul cop_rem cop_of_rem rem_rem
  rem_small rem_lt rem_mul_rem shift_le_two)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The inverse -/

/-- The two Bezout coefficients of `(D, q)`. -/
abbrev bS (D q : PTm n) : PTm n := Bezout.cur one zero (succ q) D q
abbrev bT (D q : PTm n) : PTm n := Bezout.cur zero one (succ q) D q
/-- Which Bezout identity holds. -/
abbrev bC (D q : PTm n) : PTm n := eqb (gcd D q + bT D q * q) (bS D q * D)

/-- The inverse of `D` modulo `q`. -/
abbrev inv (D q : PTm n) : PTm n := bC D q * bS D q + monus one (bC D q) * (pred q * bS D q)

theorem inv_spec {D q : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] gcd D q ≐ one) :
    Γ ⊢[PRAAx] rem (D * inv D q) q ≐ rem one q := by
  have hp := N_pos hq
  refine .orE (bezout_at D q) ?_ ?_
  · let C := (gcd D q + bT D q * q ≐ bS D q * D) :: Γ
    have h1 : C ⊢[PRAAx] _ := Prf.hyp0
    have c1 := eqb_of_eq h1
    refine (congrAp2 remF (congrMul (.eqRefl _)
      ((congrAdd ((congrMul c1 (.eqRefl _)).eqTrans (one_mul _))
        (mul_eq_zero_of_left ((congrMonus (.eqRefl _) c1).eqTrans (monus_self _)))).eqTrans (add_zero _)))
      (.eqRefl _)).eqTrans (rem_eq_of_eq hp.wk (k₁ := zero) (k₂ := bT D q)
        (withEq h1 fun e₁ => withEq hD.wk fun e₂ => by apply deriveNat; ipra_simps; rw [e₂] at e₁; linear_combination -e₁))
  · let C := (gcd D q + bS D q * D ≐ bT D q * q) :: Γ
    have h2 : C ⊢[PRAAx] _ := Prf.hyp0
    have c0 : C ⊢[PRAAx] bC D q ≐ zero := eqb_of_ne (.impI (succ_ne_zero' _ (show _ ⊢[PRAAx] two ≐ zero from by
      have f1 := natEq (Prf.hyp0 : ((gcd D q + bT D q * q ≐ bS D q * D) :: C) ⊢[PRAAx] _)
      have f2 := natEq (h2.wk : ((gcd D q + bT D q * q ≐ bS D q * D) :: C) ⊢[PRAAx] _)
      have f3 := natEq (hD.wk.wk : ((gcd D q + bT D q * q ≐ bS D q * D) :: C) ⊢[PRAAx] _)
      apply deriveNat; ipra_simps; rw [f3] at f1 f2; linear_combination f1 + f2)))
    refine (congrAp2 remF (congrMul (.eqRefl _)
      ((congrAdd (mul_eq_zero_of_left c0)
        ((congrMul ((congrMonus (.eqRefl _) c0).eqTrans (monus_zero _)) (.eqRefl _)).eqTrans (one_mul _))).eqTrans
        (zero_add _))) (.eqRefl _)).eqTrans (rem_eq_of_eq hp.wk (k₁ := one) (k₂ := pred q * bT D q)
      (withEq h2 fun e₁ => withEq hD.wk fun e₂ => withEq hp.wk fun e₃ => by
        apply deriveNat; ipra_simps; rw [e₂] at e₁; linear_combination Groth.ι (Q.mk _ (pred q)) * e₁ + e₃))

/-! ## The representative `b_d` -/

/-- `b_D = (inv · b) mod q`. -/
abbrev res (D q b : PTm n) : PTm n := rem (inv D q * b) q

theorem mul_inv_rem {D q : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] gcd D q ≐ one) (x : PTm n) :
    Γ ⊢[PRAAx] rem (D * inv D q * x) q ≐ rem x q :=
  (rem_mul_congr x (N_pos hq) (inv_spec hq hD)).eqTrans (congrAp2 remF (one_mul _) (.eqRefl _))

/-- `D b_D ≡ b`. -/
theorem res_spec {D q b : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] gcd D q ≐ one) :
    Γ ⊢[PRAAx] rem (D * res D q b) q ≐ rem b q :=
  (rem_mul_rem hq D (inv D q * b)).eqTrans ((congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl _)).eqTrans (mul_inv_rem hq hD b))

/-- `D x ≡ b` and `x < q` give `x = b_D`. -/
theorem res_unique {D q b x : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] gcd D q ≐ one)
    (hx : Γ ⊢[PRAAx] lt x q) (h : Γ ⊢[PRAAx] rem (D * x) q ≐ rem b q) : Γ ⊢[PRAAx] x ≐ res D q b :=
  (rem_small hq hx).eqSymm.eqTrans
    ((((congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] inv D q * (D * x) ≐ D * inv D q * x) (.eqRefl _)).eqTrans
      (mul_inv_rem hq hD x)).eqSymm).eqTrans ((rem_mul_rem hq (inv D q) (D * x)).eqSymm.eqTrans
        ((congrAp2 remF (congrMul (.eqRefl _) h) (.eqRefl _)).eqTrans (rem_mul_rem hq (inv D q) b))))

theorem res_lt {D q b : PTm n} (hq : Γ ⊢[PRAAx] le two q) : Γ ⊢[PRAAx] lt (res D q b) q := rem_lt hq _

/-! ## Coprimality bookkeeping -/

theorem gcd_one_left (q : PTm n) : Γ ⊢[PRAAx] gcd one q ≐ one :=
  eq_one_of_dvd_one (gcd_pos (Common.succ_pos _)) (Prf.andE₁ (gcd_dvd' (b := q) (Common.succ_pos _)))

/-- The inverse is a unit. -/
theorem inv_cop {D q : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] gcd D q ≐ one) :
    Γ ⊢[PRAAx] gcd (inv D q) q ≐ one :=
  cop_of_mul hq (cop_of_rem hq ((congrGcd ((inv_spec hq hD).eqTrans (rem_small hq hq)) (.eqRefl _)).eqTrans (gcd_one_left q)))

/-- `b_D` is reduced. -/
theorem res_cop {D q b : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] gcd D q ≐ one)
    (hb : Γ ⊢[PRAAx] gcd b q ≐ one) : Γ ⊢[PRAAx] gcd (res D q b) q ≐ one :=
  cop_rem hq (cop_mul hq (inv_cop hq hD) hb)

/-- `gcd(d, q) = 1` gives `gcd(d^h, q) = 1`. -/
theorem cop_pw {d q : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] gcd d q ≐ one) (h : PTm n) :
    Γ ⊢[PRAAx] gcd (pw d h) q ≐ one := by
  have hall : Γ ⊢[PRAAx] Fm.all (gcd (pw (Syn.shift d) (var 0)) (Syn.shift q) ≐ one) := by
    ipra_qfind (trivial) [subst_ap2, subst_ex2]
    · exact (congrGcd (pw_zero _) (.eqRefl _)).eqTrans (gcd_one_left q)
    · exact (congrGcd (pw_succ _ _) (.eqRefl _)).eqTrans (cop_mul (shift_le_two hq).wk Prf.hyp0 (Gcd.shift_coprime hd).wk)
  simpa only [Fm.subst_eq, subst_ap2, subst_ex2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.allE h hall

/-- A solution of `D m ≡ b` with reduced `b` forces `gcd(D, q) = 1`. -/
theorem cop_of_sol {D q b m : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hb : Γ ⊢[PRAAx] gcd b q ≐ one)
    (h : Γ ⊢[PRAAx] rem (D * m) q ≐ rem b q) : Γ ⊢[PRAAx] gcd D q ≐ one :=
  cop_of_mul hq ((congrGcd (mul_comm _ _) (.eqRefl _)).eqTrans (cop_of_rem hq ((congrGcd h (.eqRefl _)).eqTrans (cop_rem hq hb))))

/-! ## Transport and composition -/

/-- `(b_D)_E = b_{DE}`. -/
theorem res_comp {D E q b : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] gcd D q ≐ one)
    (hE : Γ ⊢[PRAAx] gcd E q ≐ one) : Γ ⊢[PRAAx] res E q (res D q b) ≐ res (D * E) q b :=
  res_unique hq (cop_mul hq hD hE) (res_lt hq)
    ((congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] D * E * res E q (res D q b) ≐ D * (E * res E q (res D q b))) (.eqRefl _)).eqTrans
      ((rem_mul_rem hq D _).eqSymm.eqTrans ((congrAp2 remF (congrMul (.eqRefl _)
        ((res_spec hq hE).eqTrans (rem_rem hq _))) (.eqRefl _)).eqTrans (res_spec hq hD))))

/-- The indicator transport: for reduced `b` and `D m ≡ b`-tests, `[D m ≡ b] = [gcd(D,q) = 1]·[m ≡ b_D]`. -/
theorem ind_transport {D q b m : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hb : Γ ⊢[PRAAx] gcd b q ≐ one) :
    Γ ⊢[PRAAx] eqb (rem (D * m) q) (rem b q) ≐ eqb (gcd D q) one * eqb (rem m q) (res D q b) := by
  refine .orE (eq_or_ne (gcd D q) one) (.orE (eq_or_ne (rem m q) (res D q b)) ?_ ?_) ?_
  · exact (eqb_of_eq ((rem_mul_rem hq.wk.wk D m).eqSymm.eqTrans
      ((congrAp2 remF (congrMul (.eqRefl _) Prf.hyp0) (.eqRefl _)).eqTrans (res_spec hq.wk.wk Prf.hyp1)))).eqTrans
      ((one_mul _).eqSymm.eqTrans (congrMul (eqb_of_eq Prf.hyp1).eqSymm (eqb_of_eq Prf.hyp0).eqSymm))
  · exact (eqb_of_ne (.impI (.impE Prf.hyp1
      (res_unique hq.wk.wk.wk Prf.hyp1.wk (rem_lt hq.wk.wk.wk m) ((rem_mul_rem hq.wk.wk.wk D m).eqTrans Prf.hyp0))))).eqTrans
      ((mul_zero _).eqSymm.eqTrans (congrMul (eqb_of_eq Prf.hyp1).eqSymm (eqb_of_ne Prf.hyp0).eqSymm))
  · exact (eqb_of_ne (.impI (.impE Prf.hyp1 (cop_of_sol hq.wk.wk hb.wk.wk Prf.hyp0)))).eqTrans
      ((zero_mul _).eqSymm.eqTrans (congrMul (eqb_of_ne Prf.hyp0).eqSymm (.eqRefl _)))

end LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue

export_ipra AnalyticNumberTheory.PowerResidue (gcd_one_left inv inv_spec res res_cop res_lt res_unique)
