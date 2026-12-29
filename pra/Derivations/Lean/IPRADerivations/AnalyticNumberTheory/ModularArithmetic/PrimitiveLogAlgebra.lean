import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.AdditiveCancellation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveLog
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.RewriteTactics

/-! # Group-homomorphism laws for bounded discrete logarithms modulo a prime

Proves modular addition cancellation, the multiplicative-to-additive homomorphism
laws for `PrimitiveLog.primitiveLog` on units modulo an internal prime `p`,
and the quotient cyclic character `primitiveChar R p x := rem (primitiveLog p x) R`
with binary tag `primitiveCharTag p R` for any divisor `R ∣ pred p`. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open private subst_preimage from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Right additive cancellation modulo `R` for canonical representatives `< R`. -/
theorem rem_add_right_cancel_of_lt {a b c R : PTm n}
    (ha : Γ ⊢[PRAAx] lt a R) (hb : Γ ⊢[PRAAx] lt b R)
    (heq : Γ ⊢[PRAAx] rem (a + c) R ≐ rem (b + c) R) :
    Γ ⊢[PRAAx] a ≐ b :=
  rem_add_cancel_right (Common.pos_of_one_le (le_trans (Common.one_le_succ a) ha)) ha hb heq

/-- Left additive cancellation modulo `R` for canonical representatives `< R`. -/
theorem rem_add_left_cancel_of_lt {a b c R : PTm n}
    (ha : Γ ⊢[PRAAx] lt a R) (hb : Γ ⊢[PRAAx] lt b R)
    (heq : Γ ⊢[PRAAx] rem (c + a) R ≐ rem (c + b) R) :
    Γ ⊢[PRAAx] a ≐ b :=
  rem_add_right_cancel_of_lt ha hb
    ((rem_of_eq (add_comm a c)).eqTrans (heq.eqTrans (rem_of_eq (add_comm c b))))

/-- A prime coprime to `u` does not divide `u`. -/
theorem neg_dvd_of_prime_coprime {p u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hcop : Γ ⊢[PRAAx] gcd p u ≐ one) :
    Γ ⊢[PRAAx] neg (dvd p u) := by
  refine .impI ?_
  have hpd : (dvd p u :: Γ) ⊢[PRAAx] p ≐ succ (pred p) := prime_eq_succ_pred hp.wk
  have hdp_u : (dvd p u :: Γ) ⊢[PRAAx] dvd (succ (pred p)) u :=
    dvd_congr_left hpd Prf.hyp0
  have hdp_p : (dvd p u :: Γ) ⊢[PRAAx] dvd (succ (pred p)) p :=
    dvd_congr_left hpd (dvd_refl p)
  have hdg : (dvd p u :: Γ) ⊢[PRAAx] dvd (succ (pred p)) one :=
    dvd_congr hcop.wk
      (Prf.andE₁ (.impE (Prf.andE₁ (common_at p u (pred p) (succ u))) (.andI hdp_p hdp_u)))
  have hle1 : (dvd p u :: Γ) ⊢[PRAAx] le p one :=
    le_congr hpd.eqSymm (.eqRefl one) (dvd_le hdg (congrSucc (pred_succ zero)).eqSymm)
  exact lt_irrefl one _ (le_trans hp.andE₁.wk hle1)

/-- `primitiveLog p` depends only on the residue class modulo `p`. -/
theorem primitiveLog_congr_rem {p x y : PTm n} (h : Γ ⊢[PRAAx] rem x p ≐ rem y p) :
    Γ ⊢[PRAAx] primitiveLog p x ≐ primitiveLog p y := by
  unfold primitiveLog
  ipra_rw [h] using [subst_preimage, PTm.subst_pred]

/-- Reducing the argument modulo `p` does not change `primitiveLog p`. -/
theorem primitiveLog_rem (p x : PTm n) :
    Γ ⊢[PRAAx] primitiveLog p (rem x p) ≐ primitiveLog p x :=
  primitiveLog_congr_rem (rem_rem_of_dvd (dvd_refl p))

private theorem rem_pw_one_of_rem_one {g p : PTm n} (k : PTm n)
    (h : Γ ⊢[PRAAx] rem g p ≐ rem one p) :
    Γ ⊢[PRAAx] rem (pw g k) p ≐ rem one p := by
  ipra_binduct k using [rem, pw]
  · exact rem_of_eq (pw_zero g)
  · ipra_step [ih] with [h] using [rem, pw]
    ipra_scope j sh Δ
    exact (rem_of_eq (pw_succ (sh g) j)).eqTrans
      ((Division.rem_mul_congr_all ih h).eqTrans (rem_of_eq (one_mul one)))

/-- Discrete logarithm of a power of the primitive seed. -/
theorem primitiveLog_pow_seed (p i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] primitiveLog p (pw (primitiveSeed p) i) ≐ rem i (pred p) := by
  let g := primitiveSeed p
  have gu : Γ ⊢[PRAAx] neg (dvd p g) := (primitive_seed_unit p hp).andE₂
  have hpred1 : Γ ⊢[PRAAx] le one (pred p) :=
    Common.le_of_lt_succ (le_congr (.eqRefl two) (prime_eq_succ_pred hp) hp.andE₁)
  have dm := div_mod_at (x := i) (Common.pos_of_one_le hpred1)
  have hfermat : Γ ⊢[PRAAx] rem (pw g (pred p)) p ≐ rem one p := RSA.fermat_unit_at hp gu
  have hsplit : Γ ⊢[PRAAx] pw g i ≐ pw (pw g (pred p)) (quo i (pred p)) * pw g (rem i (pred p)) :=
    (congrAp2 powF dm.andE₁ (.eqRefl g)).eqTrans
      ((pw_add g _ _).eqTrans (congrMul (pw_pow g (pred p) (quo i (pred p))).eqSymm (.eqRefl _)))
  have hgi_rem : Γ ⊢[PRAAx] rem (pw g i) p ≐ rem (pw g (rem i (pred p))) p :=
    (rem_of_eq hsplit).eqTrans
      ((Division.rem_mul_congr_all (rem_pw_one_of_rem_one (quo i (pred p)) hfermat) (.eqRefl _)).eqTrans
        (rem_of_eq (one_mul _)))
  have hlog := primitive_log p (pw g i) hp (prime_not_dvd_power p g i hp gu)
  exact primitive_index_unique hp hlog.andE₁ dm.andE₂ (hlog.andE₂.eqTrans hgi_rem)

/-- `primitiveLog p 1 = 0`. -/
theorem primitiveLog_one (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] primitiveLog p one ≐ zero :=
  (primitiveLog_congr_rem (rem_of_eq (pw_zero (primitiveSeed p)).eqSymm)).eqTrans
    ((primitiveLog_pow_seed p zero hp).eqTrans (rem_zero (pred p)))

/-- `primitiveLog p (primitiveSeed p) = 1` for odd primes (`1 < pred p`). -/
theorem primitiveLog_seed (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hgt : Γ ⊢[PRAAx] lt one (pred p)) :
    Γ ⊢[PRAAx] primitiveLog p (primitiveSeed p) ≐ one :=
  (primitiveLog_congr_rem (rem_of_eq (pw_one (primitiveSeed p)).eqSymm)).eqTrans
    ((primitiveLog_pow_seed p one hp).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans (by ipra_le!) (le_of_lt hgt))) hgt).andE₂)

/-- `primitiveLog p` maps products of units to sums modulo `pred p`. -/
theorem primitiveLog_mul {p x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] neg (dvd p x)) (hy : Γ ⊢[PRAAx] neg (dvd p y)) :
    Γ ⊢[PRAAx] primitiveLog p (x * y) ≐ rem (primitiveLog p x + primitiveLog p y) (pred p) := by
  have lx := primitive_log p x hp hx
  have ly := primitive_log p y hp hy
  have hxy : Γ ⊢[PRAAx] rem (x * y) p ≐
      rem (pw (primitiveSeed p) (primitiveLog p x + primitiveLog p y)) p :=
    (Division.rem_mul_congr_all lx.andE₂.eqSymm ly.andE₂.eqSymm).eqTrans
      (rem_of_eq (pw_add (primitiveSeed p) _ _).eqSymm)
  exact (primitiveLog_congr_rem hxy).eqTrans (primitiveLog_pow_seed p _ hp)

/-- `primitiveLog p` maps powers of units to multiples modulo `pred p`. -/
theorem primitiveLog_pow {p x : PTm n} (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] neg (dvd p x)) :
    Γ ⊢[PRAAx] primitiveLog p (pw x k) ≐ rem (k * primitiveLog p x) (pred p) := by
  ipra_binduct k using [subst_primitiveLog, pw, rem]
  · exact (primitiveLog_congr_rem (rem_of_eq (pw_zero x))).eqTrans
      ((primitiveLog_one p hp).eqTrans
        ((rem_zero (pred p)).eqSymm.eqTrans (rem_of_eq (zero_mul _).eqSymm)))
  · ipra_step [ih] with [hp, hx] using [Fermat.subst_prime, subst_primitiveLog, pw, rem]
    ipra_scope j sh Δ
    have hpow := prime_not_dvd_power (sh p) (sh x) j hp hx
    refine (primitiveLog_congr_rem (rem_of_eq (pw_succ (sh x) j))).eqTrans ?_
    refine (primitiveLog_mul hp hpow hx).eqTrans ?_
    let Lx := primitiveLog (sh p) (sh x)
    let M := pred (sh p)
    exact (rem_of_eq (congrAdd ih (.eqRefl Lx))).eqTrans
      ((Division.rem_add_congr_all (rem_rem_of_dvd (dvd_refl M)) (.eqRefl (rem Lx M))).eqTrans
        (rem_of_eq (succ_mul j Lx).eqSymm))

/-- Quotient cyclic character of order `R` derived from `primitiveLog p`. -/
def primitiveChar (R p x : PTm n) : PTm n := rem (primitiveLog p x) R

ipra_subst primitiveChar [subst_primitiveLog, rem]

/-- Binary tag form `primitiveChar R p u` with parameter `u` in slot 0. -/
def primitiveCharTag (p R : PTm 1) : PTm 2 :=
  primitiveChar (inst1 R (var 1)) (inst1 p (var 1)) (var 0)

theorem primitiveCharTag_at (p R u : PTm 1) :
    inst2 (primitiveCharTag p R) u (var 0) = primitiveChar R p u := by
  change Syn.subst ![u, var 0] (primitiveCharTag p R) = _
  simp only [primitiveCharTag, subst_primitiveChar, subst_inst1,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

theorem primitiveChar_lt {R p x : PTm n} (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] lt (primitiveChar R p x) R :=
  (div_mod_at (x := primitiveLog p x) (Common.pos_of_one_le hR)).andE₂

theorem primitiveChar_congr_rem {R p x y : PTm n} (h : Γ ⊢[PRAAx] rem x p ≐ rem y p) :
    Γ ⊢[PRAAx] primitiveChar R p x ≐ primitiveChar R p y :=
  rem_of_eq (primitiveLog_congr_rem h)

theorem primitiveChar_one {R p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] primitiveChar R p one ≐ zero :=
  (rem_of_eq (primitiveLog_one p hp)).eqTrans (rem_zero R)

theorem primitiveChar_pow_seed {R p : PTm n} (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdvd : Γ ⊢[PRAAx] dvd R (pred p)) :
    Γ ⊢[PRAAx] primitiveChar R p (pw (primitiveSeed p) i) ≐ rem i R :=
  (rem_of_eq (primitiveLog_pow_seed p i hp)).eqTrans (rem_rem_of_dvd hdvd)

theorem primitiveChar_mul {R p x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hdvd : Γ ⊢[PRAAx] dvd R (pred p))
    (hx : Γ ⊢[PRAAx] neg (dvd p x)) (hy : Γ ⊢[PRAAx] neg (dvd p y)) :
    Γ ⊢[PRAAx] primitiveChar R p (x * y) ≐ rem (primitiveChar R p x + primitiveChar R p y) R :=
  (rem_of_eq (primitiveLog_mul hp hx hy)).eqTrans
    ((rem_rem_of_dvd hdvd).eqTrans
      (Division.rem_add_congr_all (rem_rem_of_dvd (dvd_refl R)).eqSymm (rem_rem_of_dvd (dvd_refl R)).eqSymm))

theorem primitiveChar_mul_of_coprime {R p x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hdvd : Γ ⊢[PRAAx] dvd R (pred p))
    (hx : Γ ⊢[PRAAx] gcd p x ≐ one) (hy : Γ ⊢[PRAAx] gcd p y ≐ one) :
    Γ ⊢[PRAAx] primitiveChar R p (x * y) ≐ rem (primitiveChar R p x + primitiveChar R p y) R :=
  primitiveChar_mul hp hdvd (neg_dvd_of_prime_coprime hp hx) (neg_dvd_of_prime_coprime hp hy)

theorem primitiveChar_pow {R p x : PTm n} (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdvd : Γ ⊢[PRAAx] dvd R (pred p)) (hx : Γ ⊢[PRAAx] neg (dvd p x)) :
    Γ ⊢[PRAAx] primitiveChar R p (pw x k) ≐ rem (k * primitiveChar R p x) R :=
  (rem_of_eq (primitiveLog_pow k hp hx)).eqTrans
    ((rem_rem_of_dvd hdvd).eqTrans
      (Division.rem_mul_congr_all (.eqRefl (rem k R)) (rem_rem_of_dvd (dvd_refl R)).eqSymm))

#print axioms rem_add_right_cancel_of_lt
#print axioms rem_add_left_cancel_of_lt
#print axioms neg_dvd_of_prime_coprime
#print axioms primitiveLog_congr_rem
#print axioms primitiveLog_rem
#print axioms primitiveLog_pow_seed
#print axioms primitiveLog_one
#print axioms primitiveLog_seed
#print axioms primitiveLog_mul
#print axioms primitiveLog_pow
#print axioms primitiveCharTag_at
#print axioms primitiveChar_lt
#print axioms primitiveChar_congr_rem
#print axioms primitiveChar_one
#print axioms primitiveChar_pow_seed
#print axioms primitiveChar_mul
#print axioms primitiveChar_mul_of_coprime
#print axioms primitiveChar_pow

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
