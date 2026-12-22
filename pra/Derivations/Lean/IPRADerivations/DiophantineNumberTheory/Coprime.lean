import IPRADerivations.Foundations.ChineseRemainder

/-!
# Coprimality

The integer tools of `flt_ipra` (Lemma `lem:integer-tools`) that the descent proofs use:

* `gauss`: `gcd(m, a) = 1 → m ∣ a y → m ∣ y`;
* `coprime_dvd_left` and `coprime_dvd_right` pass coprimality to positive divisors of either input.
* `coprime_pow_left` and `coprime_pow_right` allow either input to be raised to any power, including zero.
* `square_of_coprime`: if `a b = c²` with `gcd(a, b) = 1` and `a ≥ 1`, then
  `a = gcd(a, c)²`.

The power identity `gcd(a^k,b^k) = gcd(a,b)^k` follows by dividing out the gcd
and raising the two coprime quotients to the same power. When `a b = c²`,
it gives `gcd(a,c)² = gcd(a²,c²) = gcd(a²,ab) = a gcd(a,b)`.

The original positive-input statements remain available alongside the versions allowing zero.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.Coprime

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Divisibility by positive terms -/

theorem dvd_of_eq' {d x w : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (h : Γ ⊢[PRAAx] x ≐ d * w) :
    Γ ⊢[PRAAx] dvd d x :=
  dvd_of_multiple h

theorem eq_of_dvd' {d x : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (h : Γ ⊢[PRAAx] dvd d x) :
    Γ ⊢[PRAAx] x ≐ d * quo x d :=
  factor_of_dvd h

theorem dvd_le' {d x : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (h : Γ ⊢[PRAAx] dvd d x)
    (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) : Γ ⊢[PRAAx] le d x :=
  dvd_le_of_pos h hx

theorem gcd_greatest' {a b d : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (ha : Γ ⊢[PRAAx] dvd d a)
    (hb : Γ ⊢[PRAAx] dvd d b) : Γ ⊢[PRAAx] dvd d (gcd a b) :=
  gcd_greatest_of_dvd ha hb

theorem gcd_dvd' {a b : PTm n} (_ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] dvd (gcd a b) a ⋏ dvd (gcd a b) b :=
  Gcd.gcd_dvd_all a b

theorem dvd_trans' {d e z : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (_he : Γ ⊢[PRAAx] e ≐ succ (pred e))
    (h₁ : Γ ⊢[PRAAx] dvd d e) (h₂ : Γ ⊢[PRAAx] dvd e z) : Γ ⊢[PRAAx] dvd d z :=
  dvd_trans_all h₁ h₂

alias one_le_of_pos := Common.one_le_of_pos

theorem eq_one_of_dvd_one {e : PTm n} (_he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (h : Γ ⊢[PRAAx] dvd e one) :
    Γ ⊢[PRAAx] e ≐ one :=
  dvd_antisymm h (dvd_of_multiple (one_mul _).eqSymm)

theorem dvd_self' {d : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) : Γ ⊢[PRAAx] dvd d d :=
  dvd_refl d

theorem dvd_add' {d x y : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hx : Γ ⊢[PRAAx] dvd d x)
    (hy : Γ ⊢[PRAAx] dvd d y) : Γ ⊢[PRAAx] dvd d (x + y) :=
  dvd_add_all hx hy

theorem dvd_sub' {d x y : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hxy : Γ ⊢[PRAAx] dvd d (x + y))
    (hy : Γ ⊢[PRAAx] dvd d y) : Γ ⊢[PRAAx] dvd d x :=
  dvd_sub_all hxy hy

theorem dvd_mul' {d x : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (c : PTm n) (hx : Γ ⊢[PRAAx] dvd d x) :
    Γ ⊢[PRAAx] dvd d (x * c) :=
  dvd_mul_all c hx

/-! ## Gauss's lemma -/

/-- `gcd(m, a) = 1 → m ∣ a y → m ∣ y`. -/
theorem gauss {m a y : PTm n} (_hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hg : Γ ⊢[PRAAx] gcd m a ≐ one)
    (h : Γ ⊢[PRAAx] dvd m (a * y)) : Γ ⊢[PRAAx] dvd m y :=
  Gcd.gauss hg h

/-! ## Coprimality of divisors and products -/

theorem coprime_dvd_left {u a b : PTm n} (_hu : Γ ⊢[PRAAx] u ≐ succ (pred u)) (hua : Γ ⊢[PRAAx] dvd u a)
    (h : Γ ⊢[PRAAx] gcd a b ≐ one) : Γ ⊢[PRAAx] gcd u b ≐ one :=
  Gcd.coprime_divisors h hua (dvd_refl b)

/-- Coprimality passes to a positive divisor of the second input. -/
theorem coprime_dvd_right {u a b : PTm n} (_hu : Γ ⊢[PRAAx] u ≐ succ (pred u)) (hub : Γ ⊢[PRAAx] dvd u b)
    (h : Γ ⊢[PRAAx] gcd a b ≐ one) : Γ ⊢[PRAAx] gcd a u ≐ one :=
  Gcd.coprime_divisors h (dvd_refl a) hub

/-- Products of factors coprime to a fixed input remain coprime to that input. -/
theorem coprime_mul_left {x y b : PTm n} (hx : Γ ⊢[PRAAx] gcd x b ≐ one)
    (hy : Γ ⊢[PRAAx] gcd y b ≐ one) : Γ ⊢[PRAAx] gcd (x*y) b ≐ one :=
  (Gcd.gcd_mul_of_coprime y hx).eqTrans hy

/-- Coprimality passes to a product even when the fixed argument is zero.
In this case each factor is one. -/
theorem coprime_mul_right {a x y : PTm n} (hx : Γ ⊢[PRAAx] gcd a x ≐ one)
    (hy : Γ ⊢[PRAAx] gcd a y ≐ one) : Γ ⊢[PRAAx] gcd a (x*y) ≐ one :=
  Gcd.coprime_symm (coprime_mul_left (Gcd.coprime_symm hx) (Gcd.coprime_symm hy))

theorem coprime_mul {a c c' : PTm n} (_ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (h₁ : Γ ⊢[PRAAx] gcd a c ≐ one)
    (h₂ : Γ ⊢[PRAAx] gcd a c' ≐ one) : Γ ⊢[PRAAx] gcd a (c * c') ≐ one :=
  coprime_mul_right h₁ h₂

/-- `gcd(d, y) = 1` and `d ∣ y` give `d = 1`. -/
theorem eq_one_of_coprime_dvd {d y : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hg : Γ ⊢[PRAAx] gcd d y ≐ one) (hy : Γ ⊢[PRAAx] dvd d y) : Γ ⊢[PRAAx] d ≐ one :=
  (Gcd.gcd_of_dvd hy).eqSymm.eqTrans (Gcd.coprime_symm hg)

/-! ## Squares and quotients by the gcd -/

/-- `x² ≤ y² → x ≤ y`. -/
alias le_of_sq_le := Common.le_of_sq_le

/-- `x² = y² → x = y`. -/
theorem sq_inj {x y : PTm n} (h : Γ ⊢[PRAAx] x * x ≐ y * y) : Γ ⊢[PRAAx] x ≐ y :=
  Common.eq_of_sq_eq h

theorem gcd_comm_one {a b : PTm n} (_hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (h : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ ⊢[PRAAx] gcd b a ≐ one :=
  Gcd.coprime_symm h

/-- A factor of a product coprime to `b` is also coprime to `b`, even at zero. -/
theorem coprime_factor_right {x y b : PTm n} (h : Γ ⊢[PRAAx] gcd (x * y) b ≐ one) :
    Γ ⊢[PRAAx] gcd y b ≐ one :=
  Gcd.coprime_divisors h (dvd_of_multiple (mul_comm x y)) (dvd_refl b)

/-- The coprimality indicator of a product is the product of the two indicators.
This also holds at modulus zero, when the indicator tests equality to one. -/
theorem coprime_bit_mul_left (x y b : PTm n) :
    Γ ⊢[PRAAx] eqb (gcd (x * y) b) one ≐ eqb (gcd x b) one * eqb (gcd y b) one := by
  refine .orE (eq_or_ne (gcd x b) one) ?_ ?_
  · have hx : (gcd x b ≐ one) :: Γ ⊢[PRAAx] gcd x b ≐ one := .hyp0
    exact (Common.congrEqb (Gcd.gcd_mul_of_coprime y hx) (.eqRefl one)).eqTrans
      ((congrMul (eqb_of_eq hx) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
  · refine (eqb_of_ne (.impI ?_)).eqTrans (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)).eqSymm
    exact .impE Prf.hyp1 (Gcd.coprime_divisors .hyp0 (dvd_of_multiple (.eqRefl (x * y))) (dvd_refl b))

theorem coprime_bit_mul_right (b x y : PTm n) :
    Γ ⊢[PRAAx] eqb (gcd b (x * y)) one ≐ eqb (gcd b x) one * eqb (gcd b y) one :=
  let swap (a c : PTm n) := Common.congrEqb (Gcd.gcd_comm (Γ := Γ) a c) (.eqRefl one)
  (swap b (x * y)).eqTrans ((coprime_bit_mul_left x y b).eqTrans (congrMul (swap x b) (swap y b)))

/-- One is coprime to every natural number, including zero. -/
theorem coprime_one (a : PTm n) : Γ ⊢[PRAAx] gcd a one ≐ one :=
  Gcd.gcd_of_dvd (dvd_of_multiple (one_mul a).eqSymm)

/-- Coprimality passes to every power of the right input. -/
theorem coprime_pow_right {a b : PTm n} (h : Γ ⊢[PRAAx] gcd a b ≐ one) (m : PTm n) :
    Γ ⊢[PRAAx] gcd a (pw b m) ≐ one := by
  ipra_qfind_at m with (gcd (Syn.shift a) (pw (Syn.shift b) (var 0)) ≐ one)
    only [Fm.subst_eq, Gcd.subst_gcd, subst_ap2]
  · exact (Gcd.congrGcd (.eqRefl a) (pw_zero b)).eqTrans (coprime_one a)
  · exact (Gcd.congrGcd (.eqRefl (Syn.shift a)) (pw_succ (Syn.shift b) (var 0))).eqTrans
      (coprime_mul_right Prf.hyp0 (Gcd.shift_coprime h).wk)

/-- Coprimality passes to every power of the left input. -/
theorem coprime_pow_left {a b : PTm n} (h : Γ ⊢[PRAAx] gcd a b ≐ one) (m : PTm n) :
    Γ ⊢[PRAAx] gcd (pw a m) b ≐ one :=
  Gcd.coprime_symm (coprime_pow_right (Gcd.coprime_symm h) m)

/-- A factor of a positive number is positive. -/
theorem pos_of_eq_mul {x e q : PTm n} (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) (h : Γ ⊢[PRAAx] x ≐ e * q) :
    Γ ⊢[PRAAx] q ≐ succ (pred q) := by
  refine .orE (zero_or_succ q) ?_ Prf.hyp0
  exact succ_ne_zero' _ (hx.wk.eqSymm.eqTrans (h.wk.eqTrans
    (mul_eq_zero_of_right Prf.hyp0)))

theorem square_alg₁ {a a₁ u e t : PTm n} (eA : Γ ⊢[PRAAx] a ≐ u * a₁) (e₁ : Γ ⊢[PRAAx] a₁ ≐ e * t) :
    Γ ⊢[PRAAx] a ≐ (u * e) * t :=
  eA.eqTrans ((congrMul (.eqRefl _) e₁).eqTrans (mul_assoc _ _ _).eqSymm)

/-- `gcd(a / g, c / g) = 1` for `g = gcd(a, c)`, `a ≥ 1`. -/
theorem coprime_quotients {a c : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] gcd (quo a (gcd a c)) (quo c (gcd a c)) ≐ one :=
  Gcd.coprime_quotients (gcd_pos (B := c) ha)

/-! ## Gcd of powers -/

/-- The gcd commutes with taking a common power, including at exponent zero. -/
theorem gcd_pow (a b k : PTm n) :
    Γ ⊢[PRAAx] gcd (pw a k) (pw b k) ≐ pw (gcd a b) k := by
  let g := gcd a b
  have d := Gcd.gcd_dvd_all (Γ := Γ) a b
  have scaled := (Gcd.congrGcd (Common.pw_factor_of_dvd k d.andE₁)
    (Common.pw_factor_of_dvd k d.andE₂)).eqTrans (Gcd.gcd_mul_left _ _ _)
  refine .orE (zero_or_succ g) ?_ ?_
  · have z : (g ≐ zero) :: Γ ⊢[PRAAx] gcd a b ≐ zero := Prf.hyp0
    have x := (gcd_eq_zero z).eqTrans z.eqSymm
    have y := (Gcd.eq_zero_right z).eqTrans z.eqSymm
    exact (Gcd.congrGcd (congrAp2 powF (.eqRefl k) x) (congrAp2 powF (.eqRefl k) y)).eqTrans
      (Gcd.gcd_of_dvd (dvd_refl _))
  · have pos : (g ≐ succ (pred g)) :: Γ ⊢[PRAAx] gcd a b ≐ succ (pred g) := Prf.hyp0
    have cop := coprime_pow_left (coprime_pow_right (Gcd.coprime_quotients pos) k) k
    exact scaled.wk.eqTrans ((congrMul (.eqRefl _) cop).eqTrans (Common.mul_one_right _))

/-- Taking a positive power reflects divisibility, allowing either base to vanish. -/
theorem dvd_of_pw_dvd_pw_all {d z e : PTm n} (he : Γ ⊢[PRAAx] e ≐ succ (pred e))
    (h : Γ ⊢[PRAAx] dvd (pw d e) (pw z e)) : Γ ⊢[PRAAx] dvd d z :=
  dvd_congr_left (Common.pw_inj he ((gcd_pow z d e).eqSymm.eqTrans (Gcd.gcd_of_dvd h)))
    (Gcd.gcd_dvd_all z d).andE₁

theorem gcd_square (a b : PTm n) :
    Γ ⊢[PRAAx] gcd (a * a) (b * b) ≐ gcd a b * gcd a b :=
  (Gcd.congrGcd (Common.pw_two a).eqSymm (Common.pw_two b).eqSymm).eqTrans
    ((gcd_pow a b two).eqTrans (Common.pw_two _))

/-- A square product determines the square of the gcd with its root. -/
theorem square_gcd {a b c : PTm n} (h : Γ ⊢[PRAAx] a * b ≐ c * c) :
    Γ ⊢[PRAAx] gcd a c * gcd a c ≐ a * gcd a b :=
  (gcd_square a c).eqSymm.eqTrans
    ((Gcd.congrGcd (.eqRefl _) h.eqSymm).eqTrans (Gcd.gcd_mul_left _ _ _))

/-! ## Coprime factors of a square -/

theorem square_alg₂ {a b c a₁ c₁ u : PTm n} (h : Γ ⊢[PRAAx] a * b ≐ c * c) (eA : Γ ⊢[PRAAx] a ≐ u * a₁)
    (eC : Γ ⊢[PRAAx] c ≐ u * c₁) : Γ ⊢[PRAAx] u * (a₁ * b) ≐ u * (u * (c₁ * c₁)) := by
  refine (mul_assoc _ _ _).eqSymm.eqTrans ((congrMul eA.eqSymm (.eqRefl _)).eqTrans ?_)
  exact h.eqTrans ((congrMul eC eC).eqTrans (by ipra_ring))

/-- A factor of a square product is square if the factors are coprime. -/
theorem square_of_coprime_all {a b c : PTm n} (hg : Γ ⊢[PRAAx] gcd a b ≐ one)
    (h : Γ ⊢[PRAAx] a * b ≐ c * c) : Γ ⊢[PRAAx] a ≐ gcd a c * gcd a c :=
  ((square_gcd h).eqTrans ((congrMul (.eqRefl _) hg).eqTrans (Common.mul_one_right _))).eqSymm

theorem square_of_coprime {a b c : PTm n} (_ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hg : Γ ⊢[PRAAx] gcd a b ≐ one) (h : Γ ⊢[PRAAx] a * b ≐ c * c) :
    Γ ⊢[PRAAx] a ≐ gcd a c * gcd a c :=
  square_of_coprime_all hg h

/-- Square divisibility reflects divisibility, including at zero. -/
theorem dvd_of_sq_dvd_sq_all {d z : PTm n} (h : Γ ⊢[PRAAx] dvd (d * d) (z * z)) :
    Γ ⊢[PRAAx] dvd d z :=
  dvd_congr_left (Common.eq_of_sq_eq ((gcd_square z d).eqSymm.eqTrans (Gcd.gcd_of_dvd h)))
    (Gcd.gcd_dvd_all z d).andE₁

theorem dvd_of_sq_dvd_sq {d z : PTm n} (_hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (_hz : Γ ⊢[PRAAx] z ≐ succ (pred z))
    (h : Γ ⊢[PRAAx] dvd (d * d) (z * z)) : Γ ⊢[PRAAx] dvd d z :=
  dvd_of_sq_dvd_sq_all h

/-! ## Closed statements -/

/-- Gauss's lemma; variables `0 = m - 1`, `1 = a`, `2 = y`. -/
abbrev gaussFormula : Fm PTm 3 :=
  gcd (succ (var 0)) (var 1) ≐ one ⟶ dvd (succ (var 0)) (var 1 * var 2) ⟶ dvd (succ (var 0)) (var 2)

theorem gauss_lemma : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 gaussFormula :=
  closeUniv 3 (.impI (.impI (gauss (Common.succ_pos _) Prf.hyp1 Prf.hyp0)))

/-- Coprime factors of a square; variables `0 = a - 1`, `1 = b`, `2 = c`. -/
abbrev squareFormula : Fm PTm 3 :=
  gcd (succ (var 0)) (var 1) ≐ one ⟶ succ (var 0) * var 1 ≐ var 2 * var 2 ⟶
    succ (var 0) ≐ gcd (succ (var 0)) (var 2) * gcd (succ (var 0)) (var 2)

theorem coprime_square : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 squareFormula :=
  closeUniv 3 (.impI (.impI (square_of_coprime (Common.succ_pos _) Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.DiophantineNumberTheory.Coprime

export_ipra DiophantineNumberTheory.Coprime (coprime_dvd_left coprime_mul coprime_quotients dvd_add' dvd_le' dvd_mul'
  dvd_of_eq' dvd_self' dvd_sub' dvd_trans' eq_of_dvd' eq_one_of_dvd_one gauss gcd_comm_one gcd_dvd' gcd_greatest'
  pos_of_eq_mul)
