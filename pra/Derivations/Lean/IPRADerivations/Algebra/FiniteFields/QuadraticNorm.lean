import IPRADerivations.Algebra.FiniteFields.ConjugateNorm
import IPRADerivations.Algebra.FiniteFields.QuadraticGenerator

/-! Compute the norm of a primitive word directly from its two base-p digits. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.Algebra.FiniteFields.Quadratic

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c g x b : PTm n}

theorem square_inverse (h : Γ ⊢[PRAAx] valid p two c) (hc : Γ ⊢[PRAAx] lt c p)
    (hb : Γ ⊢[PRAAx] lt b p) :
    let y := mul p two c b p
    Γ ⊢[PRAAx] plus p two (rem (c*(b*b)) p) (mul p two c y y) ≐ zero := by
  have r := pos h
  have z : Γ ⊢[PRAAx] plus p two c (rootOf p c) ≐ zero := by
    refine (swap h _ _).eqTrans ?_
    exact (padd_low_word r (rem_lt _ p r) hc (le_trans le_one_two (fits two))).eqTrans (root_add r hc)
  have prod : Γ ⊢[PRAAx] mul p two c (mul p two c b b) c ≐ rem (c*(b*b)) p := by
    ipra_rw [scalar_product h hb hb,comm h,scalar_product h hc (rem_lt _ p r)] using [subst_mul]
    have u := Common.pos_of_one_le r
    exact rem_mul_congr u (.eqRefl _) (rem_rem' _ u)
  dsimp only
  ipra_rw [square_basis_multiple h hb,basis_square (base h) hc,← prod,
    ← distribute h,z,right_zero h] using [subst_plus,subst_mul]

theorem generator_nonscalar (h : Γ ⊢[PRAAx] valid p two c)
    (hg : Γ ⊢[PRAAx] generator p two c g) :
    Γ ⊢[PRAAx] le p g := by
  ipra_cases (lt_or_le g p) as [low,ok] with [h,hg]
  · have high := generator_square_nonscalar h hg
    ipra_rw [scalar_product h low low] at high
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le (rem_lt _ _ (pos h)) high))
  · exact ok

theorem norm_digits (h : Γ ⊢[PRAAx] valid p two c) (hc : Γ ⊢[PRAAx] lt c p)
    (hx : Γ ⊢[PRAAx] lt x p) (hb : Γ ⊢[PRAAx] lt b p)
    (high : Γ ⊢[PRAAx] le p (plus p two x (mul p two c b p))) :
    Γ ⊢[PRAAx] power p two c (plus p two x (mul p two c b p)) (succ p) ≐
      rem (x*x + c*(b*b)) p := by
  have r := pos h
  have room := le_trans le_one_two (fits two) (Γ := Γ)
  have ns : Γ ⊢[PRAAx] le p (mul p two c b p) := by
    ipra_cases (lt_or_le (mul p two c b p) p) as [small,ok] with [high,r,hx,room]
    · have u := padd_low_word r hx small room
      exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le (lt_congr u.eqSymm (.eqRefl _) (rem_lt _ _ r)) high))
    · exact ok
  let y := mul p two c b p
  have eq := norm_identity h hx (bound h b p) ns (imaginary_square h hc hb)
  refine cancel_plus (c := mul p two c y y) h (power_lt h _ _)
    (lt_of_lt_of_le (rem_lt _ _ r) (le_base_pw le_one_two)) (eq.eqTrans ?_)
  have e := Common.pos_of_one_le r
  have sum := (padd_low_word r (rem_lt (x*x) p r) (rem_lt (c*(b*b)) p r) room).eqTrans
    (AnalyticNumberTheory.GRH.rem_add_congr e (rem_rem' _ e) (rem_rem' _ e))
  change Γ ⊢[PRAAx] plus p two _ _ ≐ _ at sum
  ipra_rw [← sum,group h,square_inverse h hc hb] using [subst_plus]
  exact (plus_zero h (lt_of_lt_of_le (rem_lt _ _ r) (le_base_pw le_one_two))).eqSymm

theorem generator_norm (h : Γ ⊢[PRAAx] valid p two c) (hc : Γ ⊢[PRAAx] lt c p)
    (hg : Γ ⊢[PRAAx] generator p two c g) :
    let x := rem g p
    let y := coef p g one
    Γ ⊢[PRAAx] power p two c g (succ p) ≐ rem (x*x + c*(y*y)) p := by
  have eq := coordinates h hg.andE₁.andE₁
  have ns := le_congr (.eqRefl _) eq.eqSymm (generator_nonscalar h hg)
  have out := norm_digits h hc (rem_lt _ _ (pos h)) (coef_lt _ _ _ (pos h)) ns
  ipra_rw [eq] at out using [subst_power]
  exact out

#print axioms square_inverse
#print axioms generator_nonscalar
#print axioms norm_digits
#print axioms generator_norm

end LeanProofs.IPRA.Algebra.FiniteFields.Quadratic
