import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.Multiplicative
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RSA
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.BinderTactics

/-! The prime powers of the ordinary conductor.
In the ordinary case the cyclotomic field of the lattice route has
conductor q₁ = 18480 · 3^t · 2^s with t = ⌊log₃ s⌋ + 5, that is
2^(s+4) · 3^(t+1) · 5 · 7 · 11. Two generated programs list its
maximal prime powers in the format read by a scan over prime powers:
the bases 2, 3, 5, 7, 11 at the positions 0, …, 4 and the exponents
one below the actual ones. The exponents of 2 and 3 are arbitrary
terms. Every base is at least two, the product of the five prime
powers is the conductor, Euler's totient of the conductor is
2^a · 3^b · 480, and the product of p^e (p − 1) over the list is
that totient. In the tower form 18480 · (3 · 3^e · 2^s) the conductor
has totient 3840 · (3 · 3^e · 2^s), and the totient of 18480 is 3840.
The module that names the admissible conductor is not imported here. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrdinaryConductor

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi coprime_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (phi_mul_at cop_both)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (phi_ppow)
open LeanProofs.IPRA.AnalyticNumberTheory.Radical (phi_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.RSA (gcd_distinct_primes)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num subst_num)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The five primes -/

private theorem p2 : Γ ⊢[PRAAx] prime (num 2 : PTm n) := prime_num 2 1 (by norm_num) (by norm_num) (by decide)
private theorem p3 : Γ ⊢[PRAAx] prime (num 3 : PTm n) := prime_num 3 1 (by norm_num) (by norm_num) (by decide)
private theorem p5 : Γ ⊢[PRAAx] prime (num 5 : PTm n) := prime_num 5 2 (by norm_num) (by norm_num) (by decide)
private theorem p7 : Γ ⊢[PRAAx] prime (num 7 : PTm n) := prime_num 7 2 (by norm_num) (by norm_num) (by decide)
private theorem p11 : Γ ⊢[PRAAx] prime (num 11 : PTm n) := prime_num 11 3 (by norm_num) (by norm_num) (by decide)

private theorem cop {a b : ℕ} (ha : Γ ⊢[PRAAx] prime (num a : PTm n)) (hb : Γ ⊢[PRAAx] prime (num b : PTm n))
    (h : a < b) : Γ ⊢[PRAAx] gcd (num a : PTm n) (num b) ≐ one :=
  gcd_distinct_primes ha hb (Common.ne_of_lt (num_lt h))

/-! ### The conductor and its totient -/

/-- The part `5 · 7 · 11` of the conductor. -/
def odd : PTm n := num 5 * (num 7 * num 11)

/-- The conductor `2^(a+1) · 3^(b+1) · 5 · 7 · 11`. -/
def conductor (a b : PTm n) : PTm n := pw (num 2) (succ a) * (pw (num 3) (succ b) * odd)

ipra_subst odd [subst_num]
ipra_subst conductor [subst_num,subst_odd]

private theorem pos7 : Γ ⊢[PRAAx] (num 7 * num 11 : PTm n) ≐ succ (pred (num 7 * num 11)) :=
  Common.pos_mul (prime_eq_succ_pred p7) (prime_eq_succ_pred p11)
private theorem posOdd : Γ ⊢[PRAAx] (odd : PTm n) ≐ succ (pred odd) :=
  Common.pos_mul (prime_eq_succ_pred p5) pos7

private theorem phi_num (k : ℕ) (hp : Γ ⊢[PRAAx] prime (num (k+1) : PTm n)) :
    Γ ⊢[PRAAx] phi (num (k+1) : PTm n) ≐ num k :=
  (phi_prime hp).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))

private theorem phi_pow (k : ℕ) (hp : Γ ⊢[PRAAx] prime (num (k+1) : PTm n)) (e : PTm n) :
    Γ ⊢[PRAAx] phi (pw (num (k+1) : PTm n) (succ e)) ≐ pw (num (k+1)) e * num k :=
  (phi_ppow hp e).eqTrans (congrMul (.eqRefl _) ((succ_monus_succ _ _).eqTrans (monus_zero _)))

theorem odd_totient : Γ ⊢[PRAAx] phi (odd : PTm n) ≐ num 240 := by
  have c57 : Γ ⊢[PRAAx] gcd (num 5 : PTm n) (num 7 * num 11) ≐ one :=
    cop_both (prime_eq_succ_pred p7) (prime_eq_succ_pred p11) (cop p5 p7 (by norm_num)) (cop p5 p11 (by norm_num))
  have e1 := phi_mul_at (prime_eq_succ_pred p5) pos7 c57
  have e2 := phi_mul_at (prime_eq_succ_pred p7) (prime_eq_succ_pred p11) (cop (Γ := Γ) p7 p11 (by norm_num))
  refine e1.eqTrans ((congrMul (phi_num 4 p5) (e2.eqTrans (congrMul (phi_num 6 p7) (phi_num 10 p11)))).eqTrans ?_)
  ipra_ring

theorem conductor_totient (a b : PTm n) :
    Γ ⊢[PRAAx] phi (conductor a b) ≐ pw (num 2) a * (pw (num 3) b * num 480) := by
  have posB : Γ ⊢[PRAAx] pw (num 3 : PTm n) (succ b) ≐ succ (pred (pw (num 3) (succ b))) :=
    Common.pos_pw (prime_eq_succ_pred p3) _
  have posA : Γ ⊢[PRAAx] pw (num 2 : PTm n) (succ a) ≐ succ (pred (pw (num 2) (succ a))) :=
    Common.pos_pw (prime_eq_succ_pred p2) _
  have posT : Γ ⊢[PRAAx] pw (num 3 : PTm n) (succ b) * odd ≐ succ (pred (pw (num 3) (succ b) * odd)) :=
    Common.pos_mul posB posOdd
  have t2 : Γ ⊢[PRAAx] gcd (num 2 : PTm n) odd ≐ one :=
    cop_both (prime_eq_succ_pred p5) pos7 (cop p2 p5 (by norm_num))
      (cop_both (prime_eq_succ_pred p7) (prime_eq_succ_pred p11) (cop p2 p7 (by norm_num)) (cop p2 p11 (by norm_num)))
  have t3 : Γ ⊢[PRAAx] gcd (num 3 : PTm n) odd ≐ one :=
    cop_both (prime_eq_succ_pred p5) pos7 (cop p3 p5 (by norm_num))
      (cop_both (prime_eq_succ_pred p7) (prime_eq_succ_pred p11) (cop p3 p7 (by norm_num)) (cop p3 p11 (by norm_num)))
  have cB : Γ ⊢[PRAAx] gcd (pw (num 3 : PTm n) (succ b)) odd ≐ one :=
    gcd_comm_one posB (coprime_pow posOdd (gcd_comm_one posOdd t3) _)
  have g2 : Γ ⊢[PRAAx] gcd (num 2 : PTm n) (pw (num 3) (succ b) * odd) ≐ one :=
    cop_both posB posOdd (coprime_pow (prime_eq_succ_pred p2) (cop p2 p3 (by norm_num)) _) t2
  have cA : Γ ⊢[PRAAx] gcd (pw (num 2 : PTm n) (succ a)) (pw (num 3) (succ b) * odd) ≐ one :=
    gcd_comm_one posA (coprime_pow posT (gcd_comm_one posT g2) _)
  have e1 := phi_mul_at posA posT cA
  have e2 := phi_mul_at posB posOdd cB
  unfold conductor
  refine e1.eqTrans ((congrMul (phi_pow 1 p2 a) (e2.eqTrans (congrMul (phi_pow 2 p3 b) odd_totient))).eqTrans ?_)
  ipra_ring

/-- With three more factors of two the conductor is `18480 · (3^b · 2^a)`. -/
theorem conductor_ordinary (a b : PTm n) :
    Γ ⊢[PRAAx] conductor (succ (succ (succ a))) b ≐ num 18480 * (pw (num 3) b * pw (num 2) a) := by
  have e : Γ ⊢[PRAAx] pw (num 2 : PTm n) (succ (succ (succ (succ a)))) ≐
      pw (num 2) a * num 2 * num 2 * num 2 * num 2 :=
    (pw_succ _ _).eqTrans (congrMul ((pw_succ _ _).eqTrans (congrMul ((pw_succ _ _).eqTrans
      (congrMul (pw_succ _ _) (.eqRefl _))) (.eqRefl _))) (.eqRefl _))
  unfold conductor odd
  refine (congrMul e (congrMul (pw_succ (num 3) b) (.eqRefl _))).eqTrans ?_
  ipra_ring

/-! ### The tower form

With `s` the field exponent and `e` the exponent of the place period, the
expression `18480 · (3 · 3^e · 2^s)` below is the admissible conductor at the base
modulus 18480 with its definitions unfolded. -/

/-- The tower form is the conductor at the exponents `s + 3` and `e + 1`. -/
theorem tower_conductor (s e : PTm n) :
    Γ ⊢[PRAAx] num 18480 * (num 3 * pw (num 3) e * pw two s) ≐
      conductor (succ (succ (succ s))) (succ e) := by
  refine Prf.eqTrans ?_ (conductor_ordinary s (succ e)).eqSymm
  refine Prf.eqTrans ?_ (congrMul (.eqRefl (num 18480))
    (congrMul (pw_succ (num 3) e).eqSymm (.eqRefl _)))
  have t : Γ ⊢[PRAAx] pw (two : PTm n) s ≐ pw (num 2) s := .eqRefl _
  ipra_rw [t]
  ipra_ring

private theorem phi_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] phi a ≐ phi b := by
  ipra_congr (phi (var 0) : PTm 1) with [h] using [phi]

/-- The totient of the tower form is `3840` times the tower degree. -/
theorem tower_totient (s e : PTm n) :
    Γ ⊢[PRAAx] phi (num 18480 * (num 3 * pw (num 3) e * pw two s)) ≐
      num 3840 * (num 3 * pw (num 3) e * pw two s) := by
  have e2 : Γ ⊢[PRAAx] pw (num 2 : PTm n) (succ (succ (succ s))) ≐ pw (num 2) s * num 2 * num 2 * num 2 :=
    (pw_succ _ _).eqTrans (congrMul ((pw_succ _ _).eqTrans (congrMul (pw_succ _ _) (.eqRefl _)))
      (.eqRefl _))
  refine (phi_congr (tower_conductor s e)).eqTrans ((conductor_totient _ _).eqTrans
    ((congrMul e2 (congrMul (pw_succ (num 3) e) (.eqRefl _))).eqTrans ?_))
  have t : Γ ⊢[PRAAx] pw (two : PTm n) s ≐ pw (num 2) s := .eqRefl _
  ipra_rw [t]
  ipra_ring

/-- Euler's totient of the base modulus. -/
theorem base_totient : Γ ⊢[PRAAx] phi (num 18480 : PTm n) ≐ num 3840 := by
  have c : Γ ⊢[PRAAx] conductor (num 3 : PTm n) zero ≐ num 18480 := by
    refine (conductor_ordinary (zero : PTm n) zero).eqTrans ?_
    ipra_rw [pw_zero (num 3 : PTm n),pw_zero (num 2 : PTm n)]
    ipra_ring
  have e2 : Γ ⊢[PRAAx] pw (num 2 : PTm n) (num 3) ≐ pw (num 2) zero * num 2 * num 2 * num 2 :=
    (pw_succ _ _).eqTrans (congrMul ((pw_succ _ _).eqTrans (congrMul (pw_succ _ _) (.eqRefl _)))
      (.eqRefl _))
  refine (phi_congr c.eqSymm).eqTrans ((conductor_totient _ _).eqTrans
    ((congrMul e2 (.eqRefl _)).eqTrans ?_))
  ipra_rw [pw_zero (num 3 : PTm n),pw_zero (num 2 : PTm n)]
  ipra_ring

/-! ### The list of maximal prime powers -/

/-- The prime bases 2, 3, 5, 7, 11 at the positions 0, …, 4. -/
def bases : PTm 2 :=
  sel (eqb (var 0) (num 0)) (num 2) (sel (eqb (var 0) (num 1)) (num 3)
    (sel (eqb (var 0) (num 2)) (num 5) (sel (eqb (var 0) (num 3)) (num 7) (num 11))))

/-- The exponents, one below the actual exponents: `α` at 2, `β` at 3, zero at 5, 7, 11. -/
def exponents (α β : PTm 1) : PTm 2 :=
  sel (eqb (var 0) (num 0)) (Syn.subst ![var 1] α)
    (sel (eqb (var 0) (num 1)) (Syn.subst ![var 1] β) zero)

theorem bases_at (k x : PTm n) :
    inst2 bases k x = sel (eqb k (num 0)) (num 2) (sel (eqb k (num 1)) (num 3)
      (sel (eqb k (num 2)) (num 5) (sel (eqb k (num 3)) (num 7) (num 11)))) := by
  simp [inst2,bases]

theorem exponents_at (α β : PTm 1) (k x : PTm n) :
    inst2 (exponents α β) k x =
      sel (eqb k (num 0)) (inst1 α x) (sel (eqb k (num 1)) (inst1 β x) zero) := by
  have ea : ∀ γ : PTm 1, Syn.subst ![k,x] (Syn.subst ![var 1] γ) = inst1 γ x := by
    intro γ
    simp only [inst1,Syn.subst_subst]
    congr 1
    funext i
    fin_cases i
    simp
  simp [inst2,exponents,ea]

private theorem nne {a b : ℕ} (h : a < b) : Γ ⊢[PRAAx] neg ((num b : PTm n) ≐ num a) :=
  Order.ne_symm (Common.ne_of_lt (num_lt h))

theorem bases_0 (x : PTm n) : Γ ⊢[PRAAx] inst2 bases (num 0) x ≐ num 2 := by
  rw [bases_at]
  exact sel_one (eqb_of_eq (.eqRefl _))
theorem bases_1 (x : PTm n) : Γ ⊢[PRAAx] inst2 bases (num 1) x ≐ num 3 := by
  rw [bases_at]
  exact (sel_zero (eqb_of_ne (nne (by norm_num)))).eqTrans (sel_one (eqb_of_eq (.eqRefl _)))
theorem bases_2 (x : PTm n) : Γ ⊢[PRAAx] inst2 bases (num 2) x ≐ num 5 := by
  rw [bases_at]
  exact (sel_zero (eqb_of_ne (nne (by norm_num)))).eqTrans ((sel_zero (eqb_of_ne (nne (by norm_num)))).eqTrans
    (sel_one (eqb_of_eq (.eqRefl _))))
theorem bases_3 (x : PTm n) : Γ ⊢[PRAAx] inst2 bases (num 3) x ≐ num 7 := by
  rw [bases_at]
  exact (sel_zero (eqb_of_ne (nne (by norm_num)))).eqTrans ((sel_zero (eqb_of_ne (nne (by norm_num)))).eqTrans
    ((sel_zero (eqb_of_ne (nne (by norm_num)))).eqTrans (sel_one (eqb_of_eq (.eqRefl _)))))
theorem bases_4 (x : PTm n) : Γ ⊢[PRAAx] inst2 bases (num 4) x ≐ num 11 := by
  rw [bases_at]
  exact (sel_zero (eqb_of_ne (nne (by norm_num)))).eqTrans ((sel_zero (eqb_of_ne (nne (by norm_num)))).eqTrans
    ((sel_zero (eqb_of_ne (nne (by norm_num)))).eqTrans (sel_zero (eqb_of_ne (nne (by norm_num))))))

theorem exponents_0 (α β : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] inst2 (exponents α β) (num 0) x ≐ inst1 α x := by
  rw [exponents_at]
  exact sel_one (eqb_of_eq (.eqRefl _))
theorem exponents_1 (α β : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] inst2 (exponents α β) (num 1) x ≐ inst1 β x := by
  rw [exponents_at]
  exact (sel_zero (eqb_of_ne (nne (by norm_num)))).eqTrans (sel_one (eqb_of_eq (.eqRefl _)))
theorem exponents_late (α β : PTm 1) (k : ℕ) (x : PTm n) :
    Γ ⊢[PRAAx] inst2 (exponents α β) (num (k+2)) x ≐ zero := by
  rw [exponents_at]
  exact (sel_zero (eqb_of_ne (nne (by omega)))).eqTrans (sel_zero (eqb_of_ne (nne (by omega))))

private theorem pick_ge (k c a d : PTm n) (ha : Γ ⊢[PRAAx] le two a) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] le two (sel (eqb k c) a d) :=
  .orE (eq_or_ne k c) (le_congr (.eqRefl _) (sel_one (eqb_of_eq Prf.hyp0)).eqSymm ha.wk)
    (le_congr (.eqRefl _) (sel_zero (eqb_of_ne Prf.hyp0)).eqSymm hd.wk)

/-- Every base is at least two, at every position. -/
theorem bases_ge_two (k x : PTm n) : Γ ⊢[PRAAx] le two (inst2 bases k x) := by
  rw [bases_at]
  exact pick_ge _ _ _ _ (num_le (a := 2) (by norm_num)) (pick_ge _ _ _ _ (num_le (a := 2) (by norm_num))
    (pick_ge _ _ _ _ (num_le (a := 2) (by norm_num)) (pick_ge _ _ _ _ (num_le (a := 2) (by norm_num))
      (num_le (a := 2) (by norm_num)))))

/-- The guard in the form used by a bounded scan of the list. -/
theorem bases_guard (k x : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶ le two (inst2 bases (var 0) (Syn.shift x))) :=
  .allI (.impI (bases_ge_two _ _))

/-! ### The product degree and the product of the prime powers -/

private theorem factor_at (α β : PTm 1) (k x : PTm n) :
    Syn.subst ![k,x] (pw bases (exponents α β) * pred bases) =
      pw (inst2 bases k x) (inst2 (exponents α β) k x) * pred (inst2 bases k x) := by
  simp only [inst2,pw,subst_ap2,PTm.subst_mul,PTm.subst_pred]

private theorem power_at (α β : PTm 1) (k x : PTm n) :
    Syn.subst ![k,x] (pw bases (succ (exponents α β))) =
      pw (inst2 bases k x) (succ (inst2 (exponents α β) k x)) := by
  simp only [inst2,pw,subst_ap2,PTm.subst_succ]

private theorem factor_value (α β : PTm 1) (k x : PTm n) {p e : PTm n}
    (hb : Γ ⊢[PRAAx] inst2 bases k x ≐ succ p) (he : Γ ⊢[PRAAx] inst2 (exponents α β) k x ≐ e) :
    Γ ⊢[PRAAx] Syn.subst ![k,x] (pw bases (exponents α β) * pred bases) ≐ pw (succ p) e * p := by
  rw [factor_at]
  have c : Γ ⊢[PRAAx] pw (inst2 bases k x) (inst2 (exponents α β) k x) * pred (inst2 bases k x) ≐
      pw (succ p) e * pred (succ p) := by
    ipra_congr (pw (var 0) (var 1) * pred (var 0) : PTm 2) with [hb, he]
  exact c.eqTrans (congrMul (.eqRefl _) (pred_succ p))

private theorem power_value (α β : PTm 1) (k x : PTm n) {p e : PTm n}
    (hb : Γ ⊢[PRAAx] inst2 bases k x ≐ p) (he : Γ ⊢[PRAAx] inst2 (exponents α β) k x ≐ e) :
    Γ ⊢[PRAAx] Syn.subst ![k,x] (pw bases (succ (exponents α β))) ≐ pw p (succ e) := by
  rw [power_at]
  ipra_congr (pw (var 0) (succ (var 1)) : PTm 2) with [hb, he]

/-- The product of `p^e (p − 1)` over the five positions. -/
theorem degree_value (α β : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (pw bases (exponents α β) * pred bases)) (num 5) x ≐
      pw (num 2) (inst1 α x) * (pw (num 3) (inst1 β x) * num 480) := by
  let body : PTm 2 := pw bases (exponents α β) * pred bases
  have s0 : Γ ⊢[PRAAx] ap2 (prodF body) (num 1) x ≐ one * (pw (num 2) (inst1 α x) * num 1) :=
    (prod_succ body (num 0) x).eqTrans (congrMul (prod_zero body x)
      (factor_value α β _ x (bases_0 x) (exponents_0 α β x)))
  have s1 : Γ ⊢[PRAAx] ap2 (prodF body) (num 2) x ≐
      one * (pw (num 2) (inst1 α x) * num 1) * (pw (num 3) (inst1 β x) * num 2) :=
    (prod_succ body (num 1) x).eqTrans (congrMul s0
      (factor_value α β _ x (bases_1 x) (exponents_1 α β x)))
  have s2 := (prod_succ body (num 2) x).eqTrans (congrMul s1
    (factor_value α β _ x (bases_2 x) (exponents_late α β 0 x)))
  have s3 := (prod_succ body (num 3) x).eqTrans (congrMul s2
    (factor_value α β _ x (bases_3 x) (exponents_late α β 1 x)))
  have s4 := (prod_succ body (num 4) x).eqTrans (congrMul s3
    (factor_value α β _ x (bases_4 x) (exponents_late α β 2 x)))
  refine s4.eqTrans ?_
  ipra_rw [pw_zero (succ (num 4) : PTm n),pw_zero (succ (num 6) : PTm n),
    pw_zero (succ (num 10) : PTm n)]
  ipra_ring

/-- The product degree of the list is the totient of the conductor. -/
theorem degree_totient (α β : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (pw bases (exponents α β) * pred bases)) (num 5) x ≐
      phi (conductor (inst1 α x) (inst1 β x)) :=
  (degree_value α β x).eqTrans (conductor_totient _ _).eqSymm

/-- The product of the five prime powers is the conductor. -/
theorem power_product (α β : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (pw bases (succ (exponents α β)))) (num 5) x ≐
      conductor (inst1 α x) (inst1 β x) := by
  let body : PTm 2 := pw bases (succ (exponents α β))
  have s0 := (prod_succ (Γ := Γ) body (num 0) x).eqTrans (congrMul (prod_zero body x)
    (power_value α β _ x (bases_0 x) (exponents_0 α β x)))
  have s1 := (prod_succ body (num 1) x).eqTrans (congrMul s0
    (power_value α β _ x (bases_1 x) (exponents_1 α β x)))
  have s2 := (prod_succ body (num 2) x).eqTrans (congrMul s1
    (power_value α β _ x (bases_2 x) (exponents_late α β 0 x)))
  have s3 := (prod_succ body (num 3) x).eqTrans (congrMul s2
    (power_value α β _ x (bases_3 x) (exponents_late α β 1 x)))
  have s4 := (prod_succ body (num 4) x).eqTrans (congrMul s3
    (power_value α β _ x (bases_4 x) (exponents_late α β 2 x)))
  refine s4.eqTrans ?_
  unfold conductor odd
  ipra_rw [pw_one (num 5 : PTm n),pw_one (num 7 : PTm n),pw_one (num 11 : PTm n)]
  ipra_ring

#print axioms conductor_totient
#print axioms conductor_ordinary
#print axioms tower_conductor
#print axioms tower_totient
#print axioms base_totient
#print axioms bases_guard
#print axioms degree_totient
#print axioms power_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrdinaryConductor
