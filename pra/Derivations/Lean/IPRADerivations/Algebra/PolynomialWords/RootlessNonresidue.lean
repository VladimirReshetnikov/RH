import IPRADerivations.Algebra.PolynomialWords.QuadraticProgression
import IPRADerivations.DiophantineNumberTheory.TwoSquaresObstruction

/-! # Rootless quadratics from a nonresidue: the class 3 modulo 4

`QuadraticSign` proves that `X² + c` has no root modulo a prime `p ≡ 1 (mod 4)`
when `c` is a nonsquare modulo `p`, and with reciprocity that `X² + q` has no
root when `p` is a nonsquare modulo an odd prime `q`. This module treats
`p ≡ 3 (mod 4)` and joins the two cases.

For `p ≡ 3 (mod 4)` the sign is reversed: `X² + c` has no root when `c` is a
nonzero square modulo `p` (`noRoot_of_square`), because a root `x` and a square
root `w` of `c` give `p ∣ x² + w²`, which forces `p ∣ w`. In particular
`X² + 1` has no root (`noRoot_one`). If `q ≡ 3 (mod 4)` is another prime,
reciprocity turns "`q` is a square modulo `p`" into "`p` is a nonsquare modulo
`q`" (`noRoot_reciprocal_three`).

Together with the earlier case: for a prime `q ≡ 3 (mod 4)` and every odd prime
`p ≠ q`, if `p` is a nonsquare modulo `q` then `X² + q` has no root modulo `p`
(`noRoot_of_nonresidue`). The prime `p` is a term. For a numeral `q` the
hypothesis is a residue class of `p` modulo `q` (`noRoot_of_class`); the cases
`q = 3` and `q = 7` are stated separately.

`noRoot_progression_three` is the form on a class modulo `4q` that also returns
`p ≡ 3 (mod 4)`: the classes `11` modulo `12` for `q = 3` and `3, 19, 27`
modulo `28` for `q = 7`. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes
open LeanProofs.IPRA.DiophantineNumberTheory
open QuadraticReciprocityGoal (signBit assumptions)
open ReciprocityClasses (sign_cases qr_opposite)
open QuadraticSupplements (root_of_sign)
open TwoSquaresObstruction (two_obstruction no_root parities_three)
open PrimesModFour (mod4_of_parities)
open ModularCertificate (rem_add_congr)
open Coprime (dvd_mul' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A prime that divides a prime is equal to it. -/
theorem prime_dvd_prime_eq {r p : PTm n} (hr : Γ ⊢[PRAAx] prime r) (hp : Γ ⊢[PRAAx] prime p)
    (hdvd : Γ ⊢[PRAAx] dvd r p) : Γ ⊢[PRAAx] r ≐ p := by
  have hrPos := Common.pos_of_two_le hr.andE₁
  have hp2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  have hEq : Γ ⊢[PRAAx] p ≐ r * quo p r := eq_of_dvd' hrPos hdvd
  have hQuo1 : Γ ⊢[PRAAx] le one (quo p r) := by
    refine .orE (zero_or_succ (quo p r)) ?_ ?_
    · have hp0 : ((quo p r ≐ zero) :: Γ) ⊢[PRAAx] p ≐ zero :=
        hEq.wk.eqTrans ((congrMul (.eqRefl r) Prf.hyp0).eqTrans (mul_zero r))
      exact .botE _ (lt_irrefl zero _ (le_congr (.eqRefl one) hp0 (le_trans (le_succ_self one) hp2.wk)))
    · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)
  have hLe : Γ ⊢[PRAAx] le r p :=
    le_congr (Common.mul_one_right r) hEq.eqSymm (mul_le_mul_left r hQuo1)
  refine .orE (lt_or_le r p) ?_ (le_antisymm hLe.wk Prf.hyp0)
  have hAll : Γ ⊢[PRAAx]
      Fm.all (le two (var 0) ⟶ lt (var 0) (Syn.shift p) ⟶ neg (dvd (var 0) (Syn.shift p))) :=
    hp.andE₂
  have hAt : (lt r p :: Γ) ⊢[PRAAx] le two r ⟶ lt r p ⟶ neg (dvd r p) := by
    ipra_elim hAll.wk at r using [Fermat.subst_prime]
  exact .botE _ (.impE (.impE (.impE hAt hr.andE₁.wk) Prf.hyp0) hdvd.wk)

private theorem sum_of_root {p c x w : PTm n} (pos : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hx : Γ ⊢[PRAAx] rem (pw x two + c) p ≐ zero)
    (hw : Γ ⊢[PRAAx] rem (w*w) p ≐ rem c p) : Γ ⊢[PRAAx] dvd p (x*x + w*w) :=
  (rem_add_congr pos (.eqRefl (rem (x*x) p)) hw).eqTrans
    ((congrAp2 remF (congrAdd (Common.pw_two x).eqSymm (.eqRefl c)) (.eqRefl p)).eqTrans hx)

/-- For a prime `p ≡ 3 (mod 4)`, `X² + c` has no root modulo `p` when `c` is a nonzero square. -/
theorem noRoot_of_square {p c : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (h3 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (unit : Γ ⊢[PRAAx] neg (rem c p ≐ zero)) (hc : Γ ⊢[PRAAx] signBit p c ≐ zero) :
    Γ ⊢[PRAAx] noRoot p c := by
  unfold noRoot
  ipra_enter [hi,eq] with [hp,hodd,h3,unit,hc] using [Fermat.subst_prime,subst_signBit]
  have pos := prime_eq_succ_pred hp
  have root := root_of_sign hc
  have both := two_obstruction hp hodd h3 (sum_of_root pos eq root.andE₂)
  exact unit.impE (root.andE₂.eqSymm.eqTrans (dvd_mul' pos _ both.andE₂))

/-- For a prime `p ≡ 3 (mod 4)`, `X² + 1` has no root modulo `p`. -/
theorem noRoot_one {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (h3 : Γ ⊢[PRAAx] par (half p) ≐ one) :
    Γ ⊢[PRAAx] noRoot p one := by
  unfold noRoot
  ipra_enter [hi,eq] with [hp,hodd,h3] using [Fermat.subst_prime]
  exact (no_root hp hodd h3 _).impE
    ((congrAp2 remF (congrAdd (Common.pw_two _).eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans eq)

/-- Primes `p ≡ q ≡ 3 (mod 4)`, `p ≠ q`: if `p` is a nonsquare modulo `q`, then `X² + q` has no
root modulo `p`. -/
theorem noRoot_reciprocal_three {p q : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (op : Γ ⊢[PRAAx] par p ≐ one) (h3p : Γ ⊢[PRAAx] par (half p) ≐ one)
    (oq : Γ ⊢[PRAAx] par q ≐ one) (h3q : Γ ⊢[PRAAx] par (half q) ≐ one)
    (ne : Γ ⊢[PRAAx] neg (p ≐ q)) (hq' : Γ ⊢[PRAAx] signBit q p ≐ one) :
    Γ ⊢[PRAAx] noRoot p q := by
  have A : Γ ⊢[PRAAx] assumptions p q := .andI hp (.andI hq (.andI op (.andI oq ne)))
  have opp := qr_opposite A h3p h3q
  have sgn : Γ ⊢[PRAAx] signBit p q ≐ zero := by
    ipra_lc natEq opp - natEq hq'
  have unit : Γ ⊢[PRAAx] neg (rem q p ≐ zero) :=
    .impI (ne.wk.impE (prime_dvd_prime_eq hp.wk hq.wk Prf.hyp0))
  exact noRoot_of_square hp op h3p unit sgn

/-- A prime `q ≡ 3 (mod 4)` and an odd prime `p ≠ q`: if `p` is a nonsquare modulo `q`, then
`X² + q` has no root modulo `p`. -/
theorem noRoot_of_nonresidue {p q : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (op : Γ ⊢[PRAAx] par p ≐ one)
    (oq : Γ ⊢[PRAAx] par q ≐ one) (h3q : Γ ⊢[PRAAx] par (half q) ≐ one)
    (ne : Γ ⊢[PRAAx] neg (p ≐ q)) (hq' : Γ ⊢[PRAAx] signBit q p ≐ one) :
    Γ ⊢[PRAAx] noRoot p q := by
  refine .orE (par_cases (half p)) ?_ ?_
  · exact noRoot_reciprocal hp.wk hq.wk oq.wk ne.wk (mod4_of_parities op.wk Prf.hyp0) hq'.wk
  · exact noRoot_reciprocal_three hp.wk hq.wk op.wk Prf.hyp0 oq.wk h3q.wk ne.wk hq'.wk

private theorem num_clash {a b : ℕ} (ne : a ≠ b) (eq : Γ ⊢[PRAAx] (num a : PTm n) ≐ num b) :
    Γ ⊢[PRAAx] Fm.bot := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact lt_irrefl _ _ (lt_congr eq (.eqRefl _) (num_lt lt))
  · exact lt_irrefl _ _ (lt_congr eq.eqSymm (.eqRefl _) (num_lt gt))

/-- A numeral prime `q ≡ 3 (mod 4)` and a class `r` of nonsquares modulo `q`: for every odd prime
`p ≡ r (mod q)`, `X² + q` has no root modulo `p`. -/
theorem noRoot_of_class {p : PTm n} {q r : ℕ} (hq : q.Prime) (q3 : q % 4 = 3)
    (miss : ∀ i < q, i*i % q ≠ r)
    (hp : Γ ⊢[PRAAx] prime p) (op : Γ ⊢[PRAAx] par p ≐ one)
    (hr : Γ ⊢[PRAAx] rem p (num q) ≐ num r) :
    Γ ⊢[PRAAx] noRoot p (num q) := by
  have m4 : Γ ⊢[PRAAx] rem (num q : PTm n) (two * two) ≐ succ two := by
    have h := num_remainder (Γ := Γ) (n := n) q 4 (by decide)
    rw [q3] at h
    exact (congrAp2 remF (.eqRefl _) (num_mul 2 2)).eqTrans h
  have par := parities_three m4
  have ne : Γ ⊢[PRAAx] neg (p ≐ num q) := by
    refine .impI ?_
    have eq := (congrAp2 remF (Prf.hyp0 (Γ := Γ) (Ax := PRAAx) (φ := p ≐ num q)) (.eqRefl (num q))).eqSymm
    have z := num_remainder (Γ := Γ) (n := n) q q hq.pos
    rw [Nat.mod_self] at z
    exact num_clash (by simpa using miss 0 hq.pos) (z.eqSymm.wk.eqTrans (eq.eqTrans hr.wk))
  exact noRoot_of_nonresidue hp (num_prime hq) op par.andE₁ par.andE₂ ne
    (sign_of_residue hq.pos miss hr)

/-- Every odd prime `p ≡ 2 (mod 3)`: `X² + 3` has no root modulo `p`. -/
theorem noRoot_three {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (op : Γ ⊢[PRAAx] par p ≐ one)
    (hr : Γ ⊢[PRAAx] rem p (num 3) ≐ num 2) : Γ ⊢[PRAAx] noRoot p (num 3) :=
  noRoot_of_class (q := 3) (r := 2) Nat.prime_three (by decide) (by decide) hp op hr

/-- Every odd prime `p ≡ 3, 5, 6 (mod 7)`: `X² + 7` has no root modulo `p`. -/
theorem noRoot_seven {p : PTm n} {r : ℕ} (class7 : r = 3 ∨ r = 5 ∨ r = 6)
    (hp : Γ ⊢[PRAAx] prime p) (op : Γ ⊢[PRAAx] par p ≐ one)
    (hr : Γ ⊢[PRAAx] rem p (num 7) ≐ num r) : Γ ⊢[PRAAx] noRoot p (num 7) := by
  refine noRoot_of_class (q := 7) (r := r) (by decide) (by decide) ?_ hp op hr
  rcases class7 with h | h | h <;> subst h <;> decide

/-- A residue class modulo `M = d·k` determines the class modulo `d`. -/
theorem class_reduction {p : PTm n} {M r d k : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (factor : M = d*k)
    (hr : Γ ⊢[PRAAx] rem p (num M) ≐ num r) :
    Γ ⊢[PRAAx] rem p (num d) ≐ num (r % d) :=
  (Division.rem_rem_of_mul (num_pos hd) (num_pos hM) (num_factor factor)).eqSymm.eqTrans
    ((congrAp2 remF hr (.eqRefl _)).eqTrans (num_remainder r d hd))

/-- The two parities of a term in the class `3` modulo the numeral `4`. -/
theorem parities_of_three {p : PTm n} (h4 : Γ ⊢[PRAAx] rem p (num 4) ≐ num 3) :
    Γ ⊢[PRAAx] (par p ≐ one) ⋏ (par (half p) ≐ one) :=
  parities_three ((congrAp2 remF (.eqRefl _) (num_mul 2 2)).eqTrans h4)

/-- Every prime `p ≡ 3 (mod 4)`: `X² + 1` has no root modulo `p`. -/
theorem noRoot_one_mod_four {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h4 : Γ ⊢[PRAAx] rem p (num 4) ≐ num 3) : Γ ⊢[PRAAx] noRoot p one :=
  noRoot_one hp (parities_of_three h4).andE₁ (parities_of_three h4).andE₂

/-- A numeral prime `q ≡ 3 (mod 4)` and a class `r` modulo `4q` with `r ≡ 3 (mod 4)` that is a
nonsquare modulo `q`: every prime `p ≡ r (mod 4q)` has `p ≡ 3 (mod 4)` and `X² + q` rootless.
The counterpart of `noRoot_progression`, which treats `r ≡ 1 (mod 4)`. -/
theorem noRoot_progression_three {p : PTm n} {q r : ℕ} (hq : q.Prime) (q3 : q % 4 = 3)
    (three4 : r % 4 = 3) (miss : ∀ i < q, i*i % q ≠ r % q)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] rem p (num (4*q)) ≐ num r) :
    Γ ⊢[PRAAx] rem p (num 4) ≐ num 3 ⋏ noRoot p (num q) := by
  have pos : 1 ≤ 4*q := by have := hq.pos; omega
  have h4 := class_reduction (d := 4) (k := q) (by decide) pos rfl hr
  rw [three4] at h4
  have res := class_reduction (d := q) (k := 4) hq.pos pos (Nat.mul_comm 4 q) hr
  exact .andI h4 (noRoot_of_class hq q3 miss hp (parities_of_three h4).andE₁ res)

/-- Every prime `p ≡ 11 (mod 12)`: `p ≡ 3 (mod 4)` and `X² + 3` has no root modulo `p`. -/
theorem noRoot_three_mod_twelve {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] rem p (num 12) ≐ num 11) :
    Γ ⊢[PRAAx] rem p (num 4) ≐ num 3 ⋏ noRoot p (num 3) :=
  noRoot_progression_three (q := 3) (r := 11) Nat.prime_three (by decide) (by decide) (by decide) hp hr

/-- Every prime `p ≡ 3, 19, 27 (mod 28)`: `p ≡ 3 (mod 4)` and `X² + 7` has no root modulo `p`. -/
theorem noRoot_seven_mod_twenty_eight {p : PTm n} {r : ℕ} (class28 : r = 3 ∨ r = 19 ∨ r = 27)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] rem p (num 28) ≐ num r) :
    Γ ⊢[PRAAx] rem p (num 4) ≐ num 3 ⋏ noRoot p (num 7) := by
  rcases class28 with h | h | h <;> subst h <;>
    exact noRoot_progression_three (q := 7) (by decide) (by decide) (by decide) (by decide) hp hr

#print axioms prime_dvd_prime_eq
#print axioms noRoot_of_square
#print axioms noRoot_one
#print axioms noRoot_reciprocal_three
#print axioms noRoot_of_nonresidue
#print axioms noRoot_of_class
#print axioms noRoot_three
#print axioms noRoot_seven
#print axioms class_reduction
#print axioms parities_of_three
#print axioms noRoot_one_mod_four
#print axioms noRoot_progression_three
#print axioms noRoot_three_mod_twelve
#print axioms noRoot_seven_mod_twenty_eight

end LeanProofs.IPRA.Algebra.PolynomialWords
