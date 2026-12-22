import IPRADerivations.DiophantineNumberTheory.Divisibility.Signed
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Prime-power divisibility of rational numbers

A rational code is divisible by p^k when its denominator is a unit
at p and its numerator is divisible by p^k. The representation lemma
allows the supplied fraction to be unreduced. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (zabs_neg dvd_zabs_add)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNormalForm
  (wellFormed denominator_positive absolute_scale_right normalize_well_formed)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalArithmetic
  (add multiply negative productDenominator product_denominator_positive
   add_guard multiply_guard negative_guard)
open RationalDeterminantPrimeIntegral (integral subst_integral)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Scalar `p`-Divisibility Helpers -/

def sDivisible (p k x : PTm n) : Fm PTm n :=
  integral p x ⋏ dvd (pw p k) (zabs (numeratorOf x))

ipra_subst sDivisible {l} [dvd, ↓IntOrder.subst_zabs]

theorem sDivisible_QF (p k x : PTm n) : (sDivisible p k x).QF := by
  simp [sDivisible, integral, dvd, neg, Fm.QF]

theorem sDivisible_congr_all {p p' k k' x y : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hk : Γ ⊢[PRAAx] k ≐ k') (hx : Γ ⊢[PRAAx] x ≐ y)
    (h : Γ ⊢[PRAAx] sDivisible p k x) : Γ ⊢[PRAAx] sDivisible p' k' y := by
  have e := Prf.eqSubst (sDivisible (var 0) (var 1) (var 2) : Fm PTm 3)
    ![p, k, x] ![p', k', y]
    (fun i => by fin_cases i <;> first | exact hp | exact hk | exact hx)
    (by simpa only [subst_sDivisible, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h)
  simpa only [subst_sDivisible, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using e

theorem sDivisible_congr (p k : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y)
    (hx : Γ ⊢[PRAAx] sDivisible p k x) : Γ ⊢[PRAAx] sDivisible p k y :=
  sDivisible_congr_all (.eqRefl p) (.eqRefl k) h hx

theorem sDivisible_congr_exp (p : PTm n) {k k' : PTm n} (x : PTm n) (h : Γ ⊢[PRAAx] k ≐ k')
    (hx : Γ ⊢[PRAAx] sDivisible p k x) : Γ ⊢[PRAAx] sDivisible p k' x :=
  sDivisible_congr_all (.eqRefl p) h (.eqRefl x) hx

theorem dvd_pw_cancel_of_not_dvd {p k g m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (_hg : Γ ⊢[PRAAx] g ≐ succ (pred g))
    (hnd : Γ ⊢[PRAAx] neg (dvd p g)) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) (g * m)) :
    Γ ⊢[PRAAx] dvd (pw p k) m :=
  Gcd.gauss (coprime_pow_left (gcd_prime hp hnd) k) hdvd

/-! ## Scalar `p`-Divisibility Closure -/

theorem sDivisible_mono {p j k x : PTm n} (_hp : Γ ⊢[PRAAx] prime p) (hjk : Γ ⊢[PRAAx] le j k)
    (hx : Γ ⊢[PRAAx] sDivisible p k x) : Γ ⊢[PRAAx] sDivisible p j x :=
  .andI hx.andE₁ (dvd_trans_all
    (dvd_of_multiple ((congrAp2 powF (eq_add_of_le hjk) (.eqRefl p)).eqTrans (pw_add _ _ _))) hx.andE₂)

theorem sDivisible_zero_exp {p x : PTm n} (hx : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] sDivisible p zero x :=
  .andI hx (dvd_congr_left (pw_zero p).eqSymm (dvd_of_multiple (one_mul _).eqSymm))

theorem sDivisible_of_represents {p k x D : PTm n} {a : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] wellFormed x)
    (hD : Γ ⊢[PRAAx] le one D) (hnd : Γ ⊢[PRAAx] neg (dvd p D))
    (hk : Γ ⊢[PRAAx] dvd (pw p k) (zabs a))
    (hrep : Γ ⊢[PRAAx] RationalArithmetic.represents x a D) :
    Γ ⊢[PRAAx] sDivisible p k x := by
  let X := zabs (numeratorOf x)
  let E := denominatorOf x
  have cross : Γ ⊢[PRAAx] zabs a * E ≐ D * X :=
    (absolute_scale_right a E).eqSymm.eqTrans
      ((zabs_congr (ZT.toZ_eq hrep)).eqTrans
        ((absolute_scale_right (numeratorOf x) D).eqTrans (mul_comm X D)))
  have hInt : Γ ⊢[PRAAx] integral p x :=
    .impI (.impE hnd.wk (dvd_trans_all Prf.hyp0 (RationalNormalForm.denominator_dvd x D a hw hrep).wk))
  have hProd := dvd_congr cross (dvd_mul_all E hk)
  exact .andI hInt (dvd_pw_cancel_of_not_dvd hp (Common.pos_of_one_le hD) hnd hProd)

theorem sDivisible_normalize {p k D : PTm n} {a : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hnd : Γ ⊢[PRAAx] neg (dvd p D))
    (hk : Γ ⊢[PRAAx] dvd (pw p k) (zabs a)) :
    Γ ⊢[PRAAx] sDivisible p k (normalize a D) :=
  sDivisible_of_represents hp (normalize_well_formed a D hD) hD hnd hk
    (normalize_preserves_value a D hD)

private theorem prod_den_not_dvd {p x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] neg (dvd p (productDenominator x y)) :=
  .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) (.impE hx.wk.wk Prf.hyp0) (.impE hy.wk.wk Prf.hyp0))

theorem sDivisible_add {p k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] sDivisible p k a) (hb : Γ ⊢[PRAAx] sDivisible p k b) :
    Γ ⊢[PRAAx] sDivisible p k (add a b) := by
  have hpPos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  have hnd := prod_den_not_dvd hp ha.andE₁ hb.andE₁
  have ht1 : Γ ⊢[PRAAx] dvd (pw p k) (zabs (numeratorOf a * ZT.ofNat (denominatorOf b))) :=
    dvd_congr (IntOrder.zabs_mul _ _).eqSymm
      (dvd_mul_all (zabs (ZT.ofNat (denominatorOf b))) ha.andE₂)
  have ht2 : Γ ⊢[PRAAx] dvd (pw p k) (zabs (numeratorOf b * ZT.ofNat (denominatorOf a))) :=
    dvd_congr (IntOrder.zabs_mul _ _).eqSymm
      (dvd_mul_all (zabs (ZT.ofNat (denominatorOf a))) hb.andE₂)
  have hnum := dvd_zabs_add hpPos ht1 ht2
  exact sDivisible_of_represents hp (add_guard a b) (product_denominator_positive a b) hnd hnum
    (RationalArithmetic.add_value a b)

theorem sDivisible_negative {p k a : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] sDivisible p k a) :
    Γ ⊢[PRAAx] sDivisible p k (negative a) :=
  sDivisible_of_represents hp (negative_guard a) (denominator_positive a) ha.andE₁
    (dvd_congr (zabs_neg (numeratorOf a)).eqSymm ha.andE₂)
    (RationalArithmetic.negative_value a)

theorem sDivisible_multiply {p j k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] sDivisible p j a) (hb : Γ ⊢[PRAAx] sDivisible p k b) :
    Γ ⊢[PRAAx] sDivisible p (j + k) (multiply a b) := by
  have hnd := prod_den_not_dvd hp ha.andE₁ hb.andE₁
  have hk := dvd_congr_left (pw_add p j k).eqSymm
    (dvd_congr (IntOrder.zabs_mul _ _).eqSymm (dvd_mul_pair ha.andE₂ hb.andE₂))
  exact sDivisible_of_represents hp (multiply_guard a b) (product_denominator_positive a b) hnd hk
    (RationalArithmetic.multiply_value a b)

#print axioms subst_sDivisible
#print axioms sDivisible_QF
#print axioms sDivisible_congr_all
#print axioms sDivisible_congr
#print axioms sDivisible_congr_exp
#print axioms dvd_pw_cancel_of_not_dvd
#print axioms sDivisible_mono
#print axioms sDivisible_zero_exp
#print axioms sDivisible_of_represents
#print axioms sDivisible_normalize
#print axioms sDivisible_add
#print axioms sDivisible_negative
#print axioms sDivisible_multiply

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
