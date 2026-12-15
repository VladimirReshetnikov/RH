import IPRADerivations.Algebra.FiniteFields.Quadratic
import IPRADerivations.Algebra.FiniteFields.GeneratorPowers
import IPRADerivations.Algebra.FiniteFields.Words.ScalarAction
import IPRADerivations.Algebra.FiniteFields.Annihilators.AnnihilatorDigits

/-! Both coordinates of a primitive quadratic word are positive.
If either vanishes then the square belongs to the prime field. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Algebra.FiniteFields.Quadratic

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c g b : PTm n}

theorem coordinates (h : Γ ⊢[PRAAx] valid p two c) (hg : Γ ⊢[PRAAx] lt g (pw p two)) :
    Γ ⊢[PRAAx] plus p two (rem g p) (mul p two c (coef p g one) p) ≐ g := by
  have read := Annihilator.trunc_next h g (le_refl two : Γ ⊢[PRAAx] lt one two)
  unfold Annihilator.trunc at read
  ipra_rw [pw_one_eq,basis_word] at read using [subst_plus,subst_mul]
  exact read.eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le (pw_one_le (pos h) two)) hg).andE₂

theorem quadratic_product_expansion (x y : PTm n)
    (h : Γ ⊢[PRAAx] valid p two c) (hx : Γ ⊢[PRAAx] lt x (pw p two))
    (hy : Γ ⊢[PRAAx] lt y (pw p two)) :
    let M := mul p two c
    Γ ⊢[PRAAx] M x y ≐ plus p two (M (coef p x zero) y) (M (coef p x one) (M p y)) := by
  have a := lt_of_lt_of_le (coef_lt p x one (pos h)) (le_base_pw le_one_two)
  have b := lt_congr (basis_word p) (.eqRefl _) (full_lt (base h) (zero_lt_pw (pos h) one))
  dsimp only
  refine (comm h x y).eqTrans ?_
  have e := coordinates h hx
  have expand := distribute h y (rem x p) (mul p two c (coef p x one) p)
  ipra_rw [e,comm h y (rem x p),comm h y (mul p two c (coef p x one) p),
    assoc h a b hy,← constant_digit (pos h) x] at expand using [subst_mul,subst_plus]
  exact expand

theorem square_basis_multiple (h : Γ ⊢[PRAAx] valid p two c) (hb : Γ ⊢[PRAAx] lt b p) :
    Γ ⊢[PRAAx] mul p two c (mul p two c b p) (mul p two c b p) ≐
      mul p two c (mul p two c b b) (mul p two c p p) := by
  have bB := lt_of_lt_of_le hb (le_base_pw le_one_two)
  have pB := lt_congr (basis_word p) (.eqRefl _) (full_lt (base h) (zero_lt_pw (pos h) one))
  refine (assoc h bB pB (bound h _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (assoc h bB bB (bound h _ _)).eqSymm
  ipra_rw [← assoc h pB bB pB,comm h p b,assoc h bB pB pB] using [subst_mul]

theorem imaginary_square (h : Γ ⊢[PRAAx] valid p two c) (hc : Γ ⊢[PRAAx] lt c p)
    (hb : Γ ⊢[PRAAx] lt b p) :
    Γ ⊢[PRAAx] lt (mul p two c (mul p two c b p) (mul p two c b p)) p := by
  ipra_rw [square_basis_multiple h hb,scalar_product h hb hb,basis_square (base h) hc,
    scalar_product h (rem_lt _ _ (pos h)) (rem_lt _ _ (pos h))] using [subst_mul]
  exact rem_lt _ _ (pos h)

theorem positive_coordinates (h : Γ ⊢[PRAAx] valid p two c) (hc : Γ ⊢[PRAAx] lt c p)
    (hg : Γ ⊢[PRAAx] generator p two c g) :
    Γ ⊢[PRAAx] le one (rem g p) ⋏ le one (coef p g one) := by
  have high := generator_square_nonscalar h hg
  have repr := coordinates h hg.andE₁.andE₁
  have hb := coef_lt p g one (pos h)
  refine .andI (OrderTactics.one_le_of_ne_zero ?_) (OrderTactics.one_le_of_ne_zero ?_)
  · ipra_enter [z] with [h,hc,hb,high,repr] using [neg]
    ipra_rw [z,zero_plus h (bound h _ _)] at repr using [subst_plus]
    have small := imaginary_square h hc hb
    ipra_rw [repr] at small using [subst_mul]
    exact lt_irrefl _ _ (lt_of_lt_of_le small high)
  · ipra_enter [z] with [h,high,repr] using [neg]
    have ha := rem_lt g p (pos h)
    ipra_rw [z,comm h zero p,right_zero h,
      plus_zero h (lt_of_lt_of_le ha (le_base_pw le_one_two))] at repr using [subst_plus,subst_mul]
    have a := lt_congr repr (.eqRefl _) ha
    ipra_rw [scalar_product h a a] at high using [subst_mul]
    exact lt_irrefl _ _ (lt_of_lt_of_le (rem_lt _ _ (pos h)) high)

/-- The bounded maximum supplies a generator with two positive coordinates. -/
theorem primitive_word (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (h : Γ ⊢[PRAAx] noRoot p c) :
    let H := rem c p
    let G := maximal p two H
    Γ ⊢[PRAAx] generator p two H G ⋏ le one (rem G p) ⋏ le one (coef p G one) :=
  let v := field hp h
  .andI (cyclic v) (positive_coordinates v (rem_lt _ _ (pos v)) (cyclic v))

#print axioms coordinates
#print axioms quadratic_product_expansion
#print axioms imaginary_square
#print axioms positive_coordinates
#print axioms primitive_word

end LeanProofs.IPRA.Algebra.FiniteFields.Quadratic
