import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.MuLambda
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.PrimePowerMangoldt
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MobiusMult
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticOrthogonality
import IPRADerivations.Core.BinderTactics

/-!
# Jacobi character as a valuation-weighted parity

Each prime valuation of the denominator contributes its multiplicity to
an integer score if the numerator is a quadratic nonresidue at that prime.
The parity of the score gives the sign on units; the gcd bit makes both
parts zero on nonunits. Complete additivity of the valuation-weighted sum
proves multiplication in the denominator, including repeated factors.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCharacter

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lw ellB)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (congrLw ell_at lw_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusMult (ev od mu_alg)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The contribution of a prime in the valuation sum is its nonsquare bit. -/
private abbrev weight : PTm 2 := monus one (rb (var 0) (var 1))

/-- The sum of prime-factor multiplicities at which the numerator is a nonsquare. -/
def score (m x : PTm n) : PTm n := Lw weight m x

/-- Positive part of the literal Jacobi evaluator. -/
def positive (m x : PTm n) : PTm n := eqb (gcd x m) one * ev (score m x)

/-- Negative part of the literal Jacobi evaluator. -/
def negative (m x : PTm n) : PTm n := eqb (gcd x m) one * od (score m x)

@[simp] theorem subst_score {k : ℕ} (σ : Fin n → PTm k) (m x : PTm n) :
    Syn.subst σ (score m x) = score (Syn.subst σ m) (Syn.subst σ x) := by
  simp only [score, Lw, subst_ap2, PTm.subst_succ, subst_pairT]

@[simp] theorem subst_positive {k : ℕ} (σ : Fin n → PTm k) (m x : PTm n) :
    Syn.subst σ (positive m x) = positive (Syn.subst σ m) (Syn.subst σ x) := by
  simp only [positive, ev, rem, PTm.subst_mul, subst_eqb, gcd, subst_ex2, subst_ap2, subst_score,
    one, two, PTm.subst_succ, PTm.subst_zero]

@[simp] theorem subst_negative {k : ℕ} (σ : Fin n → PTm k) (m x : PTm n) :
    Syn.subst σ (negative m x) = negative (Syn.subst σ m) (Syn.subst σ x) := by
  simp only [negative, od, rem, PTm.subst_mul, subst_eqb, gcd, subst_ex2, subst_ap2, subst_score,
    one, two, PTm.subst_succ, PTm.subst_zero]

private theorem weight_at (p x : PTm n) : inst2 weight p x = monus one (rb p x) := by
  simp only [inst2, PTm.subst_monus, one, PTm.subst_succ, PTm.subst_zero, rb,
    Foundations.BoundedReflection.exB, subst_ap2, subst_pairT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- At a prime the score reduces to a single nonsquare bit. -/
theorem score_prime (p x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] score p x ≐ monus one (rb p x) := by
  have expo : Γ ⊢[PRAAx] (one : PTm n) ≐ succ (pred one) := Common.succ_pos zero
  have first := congrLw (w := weight) x (pw_one (Γ := Γ) p).eqSymm
  have read := PrimePowerMangoldt.lw_pw (w := weight) hp expo x
  rw [weight_at] at read
  exact first.eqTrans (read.eqTrans ((one_mul _).eqTrans
    ((congrMul (Valuation.isP_of_prime hp) (.eqRefl _)).eqTrans (one_mul _))))

private theorem parity_at_zero : Γ ⊢[PRAAx] (ev (zero : PTm n) ≐ one) ⋏ (od zero ≐ zero) := by
  have remainder := rem_zero (Γ := Γ) (two : PTm n)
  exact .andI (eqb_of_eq remainder) ((Common.congrEqb remainder (.eqRefl one)).eqTrans
    (eqb_of_ne Mobius.zero_ne_one'))

private theorem parity_at_one : Γ ⊢[PRAAx] (ev (one : PTm n) ≐ zero) ⋏ (od one ≐ one) := by
  have remainder : Γ ⊢[PRAAx] rem one two ≐ one :=
    (Division.div_mod_of_lt (.eqRefl two) (le_refl two)).andE₂
  exact .andI ((Common.congrEqb remainder (.eqRefl zero)).eqTrans (eqb_of_ne Mobius.one_ne_zero'))
    (eqb_of_eq remainder)

/-- At a prime the literal evaluator is the existing Legendre character, including on nonunits. -/
theorem prime_parts (p x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] (positive p x ≐ inst2 quadP x p) ⋏ (negative p x ≐ inst2 quadM x p) := by
  rw [positive, negative, inst2_quadP, inst2_quadM]
  have raw := score_prime p x hp
  refine .orE (qc_rb_cases p x) ?_ ?_
  · ipra_branch nonsquare with [raw]
    have complement := (congrMonus (.eqRefl one) nonsquare).eqTrans (monus_zero one)
    have scoreOne := raw.eqTrans complement
    have evOne := (Common.congrEqb (congrAp2 remF scoreOne (.eqRefl two)) (.eqRefl zero)).eqTrans
      parity_at_one.andE₁
    have odOne := (Common.congrEqb (congrAp2 remF scoreOne (.eqRefl two)) (.eqRefl one)).eqTrans
      parity_at_one.andE₂
    exact .andI (congrMul (.eqRefl _) (evOne.eqTrans nonsquare.eqSymm))
      (congrMul (.eqRefl _) (odOne.eqTrans complement.eqSymm))
  · ipra_branch square with [raw]
    have complement := (congrMonus (.eqRefl one) square).eqTrans (monus_self one)
    have scoreZero := raw.eqTrans complement
    have evZero := (Common.congrEqb (congrAp2 remF scoreZero (.eqRefl two)) (.eqRefl zero)).eqTrans
      parity_at_zero.andE₁
    have odZero := (Common.congrEqb (congrAp2 remF scoreZero (.eqRefl two)) (.eqRefl one)).eqTrans
      parity_at_zero.andE₂
    exact .andI (congrMul (.eqRefl _) (evZero.eqTrans square.eqSymm))
      (congrMul (.eqRefl _) (odZero.eqTrans complement.eqSymm))

/-- The character with denominator one has value one everywhere. -/
theorem one_parts (x : PTm n) : Γ ⊢[PRAAx] (positive one x ≐ one) ⋏ (negative one x ≐ zero) := by
  have coprime := AnalyticNumberTheory.Order.gcd_eq_one_of_dvd
    (AnalyticNumberTheory.Order.gcd_pos_right (a := x) (Common.succ_pos (Γ := Γ) zero)) (.orI₂ (.eqRefl one))
  have scoreZero := MuLambda.lw_one (Γ := Γ) weight x
  have sameParity := congrAp2 remF scoreZero (.eqRefl two)
  have even := (Common.congrEqb sameParity (.eqRefl zero)).eqTrans parity_at_zero.andE₁
  have odd := (Common.congrEqb sameParity (.eqRefl one)).eqTrans parity_at_zero.andE₂
  exact .andI ((congrMul (eqb_of_eq coprime) even).eqTrans (one_mul one)) (mul_eq_zero_of_right odd)

/-- Complete multiplication in the positive denominator, with both natural sign parts explicit. -/
theorem denominator_product (m N x : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] (positive (m*N) x ≐ positive m x*positive N x+negative m x*negative N x) ⋏
      (negative (m*N) x ≐ positive m x*negative N x+negative m x*positive N x) := by
  have units := (Multiplicative.cop_split hm hN x).eqSymm
  have scores := lw_mul weight (y := x) hm hN
  have parities := MobiusMult.par_add (Γ := Γ) (score m x) (score N x)
  have sameParity := congrAp2 remF scores (.eqRefl two)
  exact mu_alg units ((Common.congrEqb sameParity (.eqRefl zero)).eqTrans parities.andE₁)
    ((Common.congrEqb sameParity (.eqRefl one)).eqTrans parities.andE₂)

private theorem eqb_square (a b : PTm n) :
    Γ ⊢[PRAAx] eqb a b*eqb a b ≐ eqb a b := by
  refine .orE (Common.eqb_zero_or_one a b) ?_ ?_
  · ipra_branch h
    exact (mul_eq_zero_of_left h).eqTrans h.eqSymm
  · ipra_branch h
    exact (congrMul h h).eqTrans ((one_mul one).eqTrans h.eqSymm)

/-- A square denominator gives the coprimality indicator as its positive part. -/
theorem square_parts (b x : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] (positive (b*b) x ≐ eqb (gcd x b) one) ⋏ (negative (b*b) x ≐ zero) := by
  have double : Γ ⊢[PRAAx] score (b*b) x ≐ two*score b x :=
    (lw_mul weight (y := x) hb hb).eqTrans (by dsimp only [score]; ipra_ring)
  have even := (congrAp2 remF double (.eqRefl two)).eqTrans
    ((Mobius.rem_par (two*score b x)).eqTrans (par_double (score b x)))
  have units := (Multiplicative.cop_split hb hb x).eqSymm.eqTrans (eqb_square (gcd x b) one)
  have odd := (Common.congrEqb (even.eqTrans (rem_zero two).eqSymm) (.eqRefl one)).eqTrans
    parity_at_zero.andE₂
  exact .andI ((congrMul units (eqb_of_eq even)).eqTrans (Common.mul_one_right _)) (mul_eq_zero_of_right odd)

/-- Removing a square factor of the denominator leaves only a coprimality mask. -/
theorem square_factor_parts (d b x : PTm n)
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] (positive (d*(b*b)) x ≐ positive d x*eqb (gcd x b) one) ⋏
      (negative (d*(b*b)) x ≐ negative d x*eqb (gcd x b) one) := by
  have product := denominator_product d (b*b) x hd (Common.pos_mul hb hb)
  have square := square_parts b x hb
  exact .andI (product.andE₁.eqTrans
    ((congrAdd (congrMul (.eqRefl _) square.andE₁) (mul_eq_zero_of_right square.andE₂)).eqTrans (add_zero _)))
    (product.andE₂.eqTrans
      ((congrAdd (mul_eq_zero_of_right square.andE₂) (congrMul (.eqRefl _) square.andE₁)).eqTrans (zero_add _)))

/-- Each natural sign part of the literal Jacobi evaluator is at most one. -/
theorem parts_bounded (m x : PTm n) :
    Γ ⊢[PRAAx] le (positive m x) one ⋏ le (negative m x) one := by
  have unit := Common.eqb_le_one (Γ := Γ) (gcd x m) one
  have bound (a : PTm n) : Γ ⊢[PRAAx] le (eqb (gcd x m) one*eqb (rem (score m x) two) a) one :=
    le_congr (.eqRefl _) (one_mul one) (Common.mul_le_mul unit (Common.eqb_le_one _ _))
  exact .andI (bound zero) (bound one)

private theorem weight_remainder (p x : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] inst2 weight p (rem x p) ≐ inst2 weight p x := by
  rw [weight_at, weight_at]
  exact congrMonus (.eqRefl one) (qc_rb_rem x hp)

private theorem weight_at_factor (p m x : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] (Valuation.isP p * Valuation.val p m) * inst2 weight p (rem x m) ≐
      (Valuation.isP p * Valuation.val p m) * inst2 weight p x := by
  refine .orE (Valuation.isP_01 p) ?_ ?_
  · have nonprime : (Valuation.isP p ≐ zero) :: Γ ⊢[PRAAx] Valuation.isP p ≐ zero := .hyp0
    exact (mul_eq_zero_of_left (mul_eq_zero_of_left nonprime)).eqTrans
      (mul_eq_zero_of_left (mul_eq_zero_of_left nonprime)).eqSymm
  · ipra_branch primeBit with [hm]
    have hp := Valuation.prime_of_isP primeBit
    have hp2 := hp.andE₁
    have pos := Common.pos_of_two_le hp2
    refine .orE (eq_or_ne (rem m p) zero) ?_ ?_
    · ipra_branch divides with [hm, pos]
      have factor := DiophantineNumberTheory.Coprime.eq_of_dvd' pos divides
      have reduced := Division.rem_rem_of_mul (x := x) pos hm factor
      exact congrMul (.eqRefl _) ((weight_remainder p (rem x m) pos).eqSymm.eqTrans
        ((congrInst2 weight (.eqRefl p) reduced).eqTrans (weight_remainder p x pos)))
    · ipra_branch noDivide with [hm, hp2]
      have vanishes := ValuationMul.val_zero_of_not_dvd hp2 hm noDivide
      exact (mul_eq_zero_of_left (mul_eq_zero_of_right vanishes)).eqTrans
        (mul_eq_zero_of_left (mul_eq_zero_of_right vanishes)).eqSymm

private theorem score_remainder (m x : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] score m (rem x m) ≐ score m x := by
  unfold score Lw
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] with [hm] using [rem]
  let p : PTm (n+1) := var 0
  let M := Syn.shift m
  let X := Syn.shift x
  exact (ell_at weight p M (rem X M)).eqTrans
    ((weight_at_factor p M X hm).eqTrans (ell_at weight p M X).eqSymm)

/-- The literal evaluator depends only on the numerator's residue modulo its positive denominator. -/
theorem remainder_parts (m x : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] (positive m (rem x m) ≐ positive m x) ⋏ (negative m (rem x m) ≐ negative m x) := by
  have unit := Common.congrEqb (Multiplicative.gcd_rem hm x) (.eqRefl one)
  have sameParity := congrAp2 remF (score_remainder m x hm) (.eqRefl two)
  exact .andI (congrMul unit (Common.congrEqb sameParity (.eqRefl zero)))
    (congrMul unit (Common.congrEqb sameParity (.eqRefl one)))

/-- Equal residues give equal values in the literal evaluator. -/
theorem congr_argument {m x y : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (same : Γ ⊢[PRAAx] rem x m ≐ rem y m) :
    Γ ⊢[PRAAx] (positive m x ≐ positive m y) ⋏ (negative m x ≐ negative m y) := by
  have before := remainder_parts m x hm
  have after := remainder_parts m y hm
  have samePositive : Γ ⊢[PRAAx] positive m (rem x m) ≐ positive m (rem y m) := by
    ipra_congr (positive (var 0) (var 1) : PTm 2) with [.eqRefl m, same] using [subst_positive]
  have sameNegative : Γ ⊢[PRAAx] negative m (rem x m) ≐ negative m (rem y m) := by
    ipra_congr (negative (var 0) (var 1) : PTm 2) with [.eqRefl m, same] using [subst_negative]
  exact .andI (before.andE₁.eqSymm.eqTrans (samePositive.eqTrans after.andE₁))
    (before.andE₂.eqSymm.eqTrans (sameNegative.eqTrans after.andE₂))

#print axioms prime_parts
#print axioms one_parts
#print axioms denominator_product
#print axioms square_parts
#print axioms square_factor_parts
#print axioms parts_bounded
#print axioms remainder_parts
#print axioms congr_argument

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCharacter
