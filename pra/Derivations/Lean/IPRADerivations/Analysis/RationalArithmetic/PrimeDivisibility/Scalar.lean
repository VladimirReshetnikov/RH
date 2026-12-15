import IPRADerivations.DiophantineNumberTheory.Divisibility.Signed
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler
import IPRADerivations.Combinatorics.LegendreDigits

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
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_mul zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' eq_of_dvd' dvd_trans' dvd_add' dvd_sub' dvd_mul' gcd_greatest')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul val_zero_of_not_dvd not_dvd_one)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (le_val_of_dvd dvd_of_le_val)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_dvd_pw)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (pos_mul')
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalNormalForm
  (wellFormed denominator_positive absolute_scale_right subst_wellFormed normalize_well_formed)
open RationalIntegerNormalization
  (normalize divisor divisor_positive reduced_numerator_identity reduced_denominator_identity
   normalize_preserves_value)
open RationalArithmetic
  (add multiply negative productDenominator product_denominator_positive
   add_guard multiply_guard negative_guard)
open RationalDeterminantPrimeIntegral (integral subst_integral)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-! ## Scalar `p`-Divisibility Helpers -/

def sDivisible (p k x : PTm n) : Fm PTm n :=
  integral p x ⋏ dvd (pw p k) (zabs (numeratorOf x))

@[simp] theorem subst_sDivisible {l : ℕ} (σ : Fin n → PTm l) (p k x : PTm n) :
    Fm.subst (sDivisible p k x) σ =
      sDivisible (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ x) := by
  simp only [sDivisible, Fm.subst_and, subst_integral, dvd, Fm.subst_eq, subst_ap2,
    Foundations.GapDecision.subst_zabs, subst_numeratorOf, PTm.subst_zero]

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
    (hp : Γ ⊢[PRAAx] prime p) (hg : Γ ⊢[PRAAx] g ≐ succ (pred g))
    (hnd : Γ ⊢[PRAAx] neg (dvd p g)) (hdvd : Γ ⊢[PRAAx] dvd (pw p k) (g * m)) :
    Γ ⊢[PRAAx] dvd (pw p k) m := by
  have hp2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  refine .orE (zero_or_succ m) ?_ ?_
  · exact dvd_of_eq' (pw_pos' (Common.pos_of_two_le hp2) k).wk (w := zero)
      (Prf.hyp0.eqTrans (mul_zero _).eqSymm)
  · have hk : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] le k (val p (g * m)) :=
      le_val_of_dvd hp2.wk (pos_mul' hg.wk Prf.hyp0) hdvd.wk
    have hmul : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] val p (g * m) ≐ val p g + val p m :=
      val_mul hp.wk hg.wk Prf.hyp0
    have hvg : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] val p g ≐ zero :=
      val_zero_of_not_dvd hp2.wk hg.wk hnd.wk
    have hval : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] le k (val p m) :=
      le_congr (.eqRefl _) (hmul.eqTrans ((congrAdd hvg (.eqRefl _)).eqTrans (zero_add _))) hk
    exact dvd_of_le_val hp2.wk hval

/-! ## Scalar `p`-Divisibility Closure -/

theorem sDivisible_mono {p j k x : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hjk : Γ ⊢[PRAAx] le j k)
    (hx : Γ ⊢[PRAAx] sDivisible p k x) : Γ ⊢[PRAAx] sDivisible p j x :=
  .andI hx.andE₁
    (dvd_trans' (pw_pos' (Common.pos_of_two_le hp.andE₁) j)
      (pw_pos' (Common.pos_of_two_le hp.andE₁) k) (pw_dvd_pw hp.andE₁ hjk) hx.andE₂)

theorem sDivisible_zero_exp {p x : PTm n} (hx : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] sDivisible p zero x :=
  .andI hx ((congrAp2 remF (.eqRefl _) (pw_zero p)).eqTrans (rem_one _))

theorem sDivisible_of_represents {p k x D : PTm n} {a : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] wellFormed x)
    (hD : Γ ⊢[PRAAx] le one D) (hnd : Γ ⊢[PRAAx] neg (dvd p D))
    (hk : Γ ⊢[PRAAx] dvd (pw p k) (zabs a))
    (hrep : Γ ⊢[PRAAx] RationalArithmetic.represents x a D) :
    Γ ⊢[PRAAx] sDivisible p k x := by
  let X := zabs (numeratorOf x)
  let E := denominatorOf x
  have hpPos : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_two_le hp.andE₁
  have cross : Γ ⊢[PRAAx] zabs a * E ≐ D * X :=
    (absolute_scale_right a E).eqSymm.eqTrans
      ((zabs_congr (ZT.toZ_eq hrep)).eqTrans
        ((absolute_scale_right (numeratorOf x) D).eqTrans (mul_comm X D)))
  have hInt : Γ ⊢[PRAAx] integral p x := by
    refine .impI ?_
    have hpd : (dvd p E :: Γ) ⊢[PRAAx] dvd p (D * X) :=
      dvd_congr cross.wk (dvd_congr (mul_comm _ _) (dvd_mul' hpPos.wk (zabs a) Prf.hyp0))
    refine .orE (euclid_lemma_at hp.wk hpd) (.botE _ (.impE hnd.wk.wk Prf.hyp0)) ?_
    have hgcd : (dvd p X :: dvd p E :: Γ) ⊢[PRAAx] gcd X E ≐ one := hw.andE₂.andE₂.wk.wk
    have hdiv : (dvd p X :: dvd p E :: Γ) ⊢[PRAAx] dvd p (gcd X E) :=
      gcd_greatest' hpPos.wk.wk Prf.hyp0 Prf.hyp0.wk
    exact .botE _ (.impE (not_dvd_one hp.andE₁.wk.wk) (dvd_congr hgcd hdiv))
  have hProd : Γ ⊢[PRAAx] dvd (pw p k) (D * X) :=
    dvd_congr cross (dvd_mul' (pw_pos' hpPos k) E hk)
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
  have hpPos := pw_pos' (Common.pos_of_two_le hp.andE₁) k
  have hnd := prod_den_not_dvd hp ha.andE₁ hb.andE₁
  have ht1 : Γ ⊢[PRAAx] dvd (pw p k) (zabs (numeratorOf a * ZT.ofNat (denominatorOf b))) :=
    dvd_congr (Foundations.GapDecision.zabs_mul _ _).eqSymm
      (dvd_mul' hpPos (zabs (ZT.ofNat (denominatorOf b))) ha.andE₂)
  have ht2 : Γ ⊢[PRAAx] dvd (pw p k) (zabs (numeratorOf b * ZT.ofNat (denominatorOf a))) :=
    dvd_congr (Foundations.GapDecision.zabs_mul _ _).eqSymm
      (dvd_mul' hpPos (zabs (ZT.ofNat (denominatorOf a))) hb.andE₂)
  have hnum := dvd_zabs_add hpPos ht1 ht2
  exact sDivisible_of_represents hp (add_guard a b) (product_denominator_positive a b) hnd hnum
    (RationalArithmetic.add_value a b)

theorem sDivisible_negative {p k a : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] sDivisible p k a) :
    Γ ⊢[PRAAx] sDivisible p k (negative a) :=
  sDivisible_of_represents hp (negative_guard a) (denominator_positive a) ha.andE₁
    (dvd_congr (zabs_neg (numeratorOf a)).eqSymm ha.andE₂)
    (RationalArithmetic.negative_value a)

private theorem dvd_mul_mul' {a b x y : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h₁ : Γ ⊢[PRAAx] dvd a x) (h₂ : Γ ⊢[PRAAx] dvd b y) :
    Γ ⊢[PRAAx] dvd (a * b) (x * y) := by
  refine dvd_of_eq' (pos_mul' ha hb) (w := quo x a * quo y b) ?_
  exact (congrMul (eq_of_dvd' ha h₁) (eq_of_dvd' hb h₂)).eqTrans (by ipra_ring)

theorem sDivisible_multiply {p j k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] sDivisible p j a) (hb : Γ ⊢[PRAAx] sDivisible p k b) :
    Γ ⊢[PRAAx] sDivisible p (j + k) (multiply a b) := by
  have hpPos := Common.pos_of_two_le hp.andE₁
  have hnd := prod_den_not_dvd hp ha.andE₁ hb.andE₁
  have hdvd : Γ ⊢[PRAAx] dvd (pw p j * pw p k) (zabs (numeratorOf a * numeratorOf b)) := by
    refine dvd_congr (Foundations.GapDecision.zabs_mul (numeratorOf a) (numeratorOf b)).eqSymm ?_
    exact dvd_mul_mul' (pw_pos' hpPos j) (pw_pos' hpPos k) ha.andE₂ hb.andE₂
  have hk : Γ ⊢[PRAAx] dvd (pw p (j + k)) (zabs (numeratorOf a * numeratorOf b)) :=
    dvd_congr_left (pw_add p j k).eqSymm hdvd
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
