import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Scalar
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticDivision
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianTranslatedNonconstant
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Prime-power divisibility of Gaussian rationals

Apply the rational criterion to both components. Products add
exponents and bounded sums preserve their common exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open GaussianRationalHorner (qzero qadd qmul represents canonical)
open GaussianRationalSyntheticDivision (qzero_canonical qone_canonical)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalConjugation (point)
open GaussianRationalReciprocal (power power_zero power_succ subst_power qone)
open GaussianRationalFiniteSum (subst_sum)
open GaussianTranslatedNonconstant (recode)
open ComplexLogarithmRemainder (re im)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def qDivisible (p k q : PTm n) : Fm PTm n :=
  sDivisible p k (fstT q) ⋏ sDivisible p k (sndT q)

def qIntegral (p q : PTm n) : Fm PTm n := qDivisible p zero q

@[simp] theorem subst_qDivisible {l : ℕ} (σ : Fin n → PTm l) (p k q : PTm n) :
    Fm.subst (qDivisible p k q) σ =
      qDivisible (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ q) := by
  simp only [qDivisible, Fm.subst_and, subst_sDivisible, subst_fstT, subst_sndT]

@[simp] theorem subst_qIntegral {l : ℕ} (σ : Fin n → PTm l) (p q : PTm n) :
    Fm.subst (qIntegral p q) σ = qIntegral (Syn.subst σ p) (Syn.subst σ q) := by
  simp only [qIntegral, subst_qDivisible, PTm.subst_zero]

theorem qDivisible_QF (p k q : PTm n) : (qDivisible p k q).QF :=
  ⟨sDivisible_QF _ _ _, sDivisible_QF _ _ _⟩

theorem qIntegral_QF (p q : PTm n) : (qIntegral p q).QF := qDivisible_QF _ _ _

theorem qDivisible_congr (p k : PTm n) {q r : PTm n} (h : Γ ⊢[PRAAx] q ≐ r)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) : Γ ⊢[PRAAx] qDivisible p k r :=
  .andI (sDivisible_congr p k (congrFst h) hq.andE₁)
    (sDivisible_congr p k (congrSnd h) hq.andE₂)

theorem qIntegral_congr (p : PTm n) {q r : PTm n} (h : Γ ⊢[PRAAx] q ≐ r)
    (hq : Γ ⊢[PRAAx] qIntegral p q) : Γ ⊢[PRAAx] qIntegral p r :=
  qDivisible_congr p zero h hq

theorem qDivisible_congr_exp (p : PTm n) {k k' : PTm n} (q : PTm n) (h : Γ ⊢[PRAAx] k ≐ k')
    (hq : Γ ⊢[PRAAx] qDivisible p k q) : Γ ⊢[PRAAx] qDivisible p k' q :=
  .andI (sDivisible_congr_exp p (fstT q) h hq.andE₁)
    (sDivisible_congr_exp p (sndT q) h hq.andE₂)

theorem qDivisible_congr_prime {p p' : PTm n} (k q : PTm n) (h : Γ ⊢[PRAAx] p ≐ p')
    (hq : Γ ⊢[PRAAx] qDivisible p k q) : Γ ⊢[PRAAx] qDivisible p' k q :=
  .andI (sDivisible_congr_all h (.eqRefl k) (.eqRefl (fstT q)) hq.andE₁)
    (sDivisible_congr_all h (.eqRefl k) (.eqRefl (sndT q)) hq.andE₂)

theorem qDivisible_mono {p j k q : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hjk : Γ ⊢[PRAAx] le j k)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) : Γ ⊢[PRAAx] qDivisible p j q :=
  .andI (sDivisible_mono hp hjk hq.andE₁) (sDivisible_mono hp hjk hq.andE₂)

theorem qDivisible_of_represents {p k q a D : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hcan : Γ ⊢[PRAAx] canonical q)
    (hD : Γ ⊢[PRAAx] le one D) (hnd : Γ ⊢[PRAAx] neg (dvd p D))
    (hre : Γ ⊢[PRAAx] dvd (pw p k) (zabs (re a)))
    (him : Γ ⊢[PRAAx] dvd (pw p k) (zabs (im a)))
    (hrep : Γ ⊢[PRAAx] represents q a D) :
    Γ ⊢[PRAAx] qDivisible p k q :=
  .andI
    (sDivisible_of_represents hp hcan.andE₂.andE₁ hD hnd hre hrep.andE₁)
    (sDivisible_of_represents hp hcan.andE₂.andE₂ hD hnd him hrep.andE₂)

theorem qDivisible_qzero (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qDivisible p k (qzero : PTm n) := by
  have hpPos := pw_pos' (Common.pos_of_two_le hp.andE₁) k
  have hzero : Γ ⊢[PRAAx] dvd (pw p k) zero := dvd_of_eq' hpPos (w := zero) (mul_zero _).eqSymm
  have hre : Γ ⊢[PRAAx]
      dvd (pw p k) (zabs (re (ComplexLogarithmRemainder.zeroCode : PTm n))) :=
    dvd_congr
      ((zabs_congr (ComplexLogarithmRemainder.eval_re_code (Γ := Γ) (ZT.ofNat zero) (ZT.ofNat zero))).eqTrans
        (zabs_ofNat zero)).eqSymm hzero
  have him : Γ ⊢[PRAAx]
      dvd (pw p k) (zabs (im (ComplexLogarithmRemainder.zeroCode : PTm n))) :=
    dvd_congr
      ((zabs_congr (ComplexLogarithmRemainder.eval_im_code (Γ := Γ) (ZT.ofNat zero) (ZT.ofNat zero))).eqTrans
        (zabs_ofNat zero)).eqSymm hzero
  exact qDivisible_of_represents hp qzero_canonical (le_refl one) (not_dvd_one hp.andE₁)
    hre him (GaussianRationalHorner.zero_represents one)

theorem qIntegral_qone (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (qone : PTm n) := by
  have hone := not_dvd_one hp.andE₁
  have hz0 : Γ ⊢[PRAAx]
      dvd (pw p zero) (zabs (re (ComplexLogarithmRemainder.oneCode : PTm n))) :=
    (congrAp2 remF (.eqRefl _) (pw_zero p)).eqTrans (rem_one _)
  have hz1 : Γ ⊢[PRAAx]
      dvd (pw p zero) (zabs (im (ComplexLogarithmRemainder.oneCode : PTm n))) :=
    (congrAp2 remF (.eqRefl _) (pw_zero p)).eqTrans (rem_one _)
  exact qDivisible_of_represents hp qone_canonical
    (le_refl one) hone hz0 hz1 (GaussianRationalHorner.ofGaussian_represents _ one (le_refl one))

theorem qDivisible_qadd {p k q r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) (hr : Γ ⊢[PRAAx] qDivisible p k r) :
    Γ ⊢[PRAAx] qDivisible p k (qadd q r) :=
  .andI
    (sDivisible_congr p k (fst_pair _ _).eqSymm (sDivisible_add hp hq.andE₁ hr.andE₁))
    (sDivisible_congr p k (snd_pair _ _).eqSymm (sDivisible_add hp hq.andE₂ hr.andE₂))

theorem qDivisible_qnegative {p k q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) :
    Γ ⊢[PRAAx] qDivisible p k (qnegative q) :=
  .andI
    (sDivisible_congr p k (fst_pair _ _).eqSymm (sDivisible_negative hp hq.andE₁))
    (sDivisible_congr p k (snd_pair _ _).eqSymm (sDivisible_negative hp hq.andE₂))

theorem qDivisible_qsub {p k q r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) (hr : Γ ⊢[PRAAx] qDivisible p k r) :
    Γ ⊢[PRAAx] qDivisible p k (qsub q r) :=
  qDivisible_qadd hp hq (qDivisible_qnegative hp hr)

theorem qDivisible_qmul {p j k q r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p j q) (hr : Γ ⊢[PRAAx] qDivisible p k r) :
    Γ ⊢[PRAAx] qDivisible p (j + k) (qmul q r) :=
  .andI
    (sDivisible_congr p (j + k) (fst_pair _ _).eqSymm
      (sDivisible_add hp (sDivisible_multiply hp hq.andE₁ hr.andE₁)
        (sDivisible_negative hp (sDivisible_multiply hp hq.andE₂ hr.andE₂))))
    (sDivisible_congr p (j + k) (snd_pair _ _).eqSymm
      (sDivisible_add hp (sDivisible_multiply hp hq.andE₁ hr.andE₂)
        (sDivisible_multiply hp hq.andE₂ hr.andE₁)))

theorem qDivisible_point {p k q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) :
    Γ ⊢[PRAAx] qDivisible p k (point q) :=
  qDivisible_qadd hp (qDivisible_qzero p k hp)
    (.andI (sDivisible_congr p k (fst_pair _ _).eqSymm hq.andE₁)
      (sDivisible_congr p k (snd_pair _ _).eqSymm (sDivisible_negative hp hq.andE₂)))

theorem qDivisible_recode {p k q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qDivisible p k q) :
    Γ ⊢[PRAAx] qDivisible p k (recode q) :=
  qDivisible_qadd hp (qDivisible_qzero p k hp) hq

theorem qIntegral_point {p q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qIntegral p q) : Γ ⊢[PRAAx] qIntegral p (point q) :=
  qDivisible_point hp hq

theorem qIntegral_recode {p q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] qIntegral p q) : Γ ⊢[PRAAx] qIntegral p (recode q) :=
  qDivisible_recode hp hq

theorem qDivisible_power {p u c : PTm n} (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] qDivisible p u c) :
    Γ ⊢[PRAAx] qDivisible p (u * k) (power c k) := by
  ipra_induct k using [subst_qDivisible,subst_power]
  · exact qDivisible_congr_exp p (power c zero) (mul_zero u).eqSymm
      (qDivisible_congr p zero (power_zero c).eqSymm (qIntegral_qone p hp))
  · ipra_step [ih] with [hp,hc] using [subst_prime,subst_qDivisible,subst_power]
    exact qDivisible_congr _ _ (power_succ _ _).eqSymm
      (qDivisible_congr_exp _ _ (mul_succ _ _).eqSymm (qDivisible_qmul hp ih hc))

def qDivisibleTerms (p k : PTm n) (t : PTm 2) (T x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    qDivisible (Syn.shift p) (Syn.shift k) (inst2 t (var 0) (Syn.shift x)))

ipra_subst qDivisibleTerms [subst_qDivisible, subst_inst2, Syn.subst_shift, Syn.shift_subst]

theorem qDivisible_term {p k : PTm n} (t : PTm 2) {T x i : PTm n}
    (h : Γ ⊢[PRAAx] qDivisibleTerms p k t T x) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] qDivisible p k (inst2 t i x) := by
  ipra_elim h at i with [hi] using [qDivisibleTerms,subst_qDivisible,subst_inst2]

theorem qDivisible_sum {p k : PTm n} (t : PTm 2) (T x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] qDivisibleTerms p k t T x) :
    Γ ⊢[PRAAx] qDivisible p k (GaussianRationalFiniteSum.sum t T x) := by
  ipra_induct_upto T using [subst_qDivisible,subst_sum]
  · exact qDivisible_congr p k (GaussianRationalFiniteSum.sum_zero t x).eqSymm
      (qDivisible_qzero p k hp)
  · ipra_step [ih,hi] with [hp,h] using [subst_prime,subst_qDivisible,subst_sum,subst_qDivisibleTerms]
    exact qDivisible_congr _ _ (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
      (qDivisible_qadd hp ih (qDivisible_term t h hi))

#print axioms subst_qDivisible
#print axioms subst_qIntegral
#print axioms qDivisible_QF
#print axioms qIntegral_QF
#print axioms qDivisible_congr
#print axioms qIntegral_congr
#print axioms qDivisible_congr_exp
#print axioms qDivisible_congr_prime
#print axioms qDivisible_mono
#print axioms qDivisible_of_represents
#print axioms qDivisible_qzero
#print axioms qIntegral_qone
#print axioms qDivisible_qadd
#print axioms qDivisible_qnegative
#print axioms qDivisible_qsub
#print axioms qDivisible_qmul
#print axioms qDivisible_point
#print axioms qDivisible_recode
#print axioms qIntegral_point
#print axioms qIntegral_recode
#print axioms qDivisible_power
#print axioms qDivisible_term
#print axioms qDivisible_sum

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
