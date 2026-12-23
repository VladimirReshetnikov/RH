import IPRADerivations.Foundations.WeightedFibers
import IPRADerivations.Foundations.BoundedSumSearch

/-! # A contributing index in a weighted fiber

A nonzero fiber has an explicit member of nonzero weight. Conversely
each input contributes at most the total weight at its image. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open BoundedReflection (wit wit_of_sum_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def contributor (f g : PTm 2) (J x y i : PTm n) :=
  wit (rowB (routed f g)) J (pairT i (pairT x y))

theorem member_spec (f g : PTm 2) {J x y i : PTm n}
    (nz : Γ ⊢[PRAAx] neg (fiber f g J x y i ≐ zero)) :
    let j := contributor f g J x y i
    Γ ⊢[PRAAx] lt j J ⋏ inst2 g j y ≐ i ⋏ neg (inst2 f j x ≐ zero) := by
  intro j
  have e := fiber_sum (Γ := Γ) f g J x y i
  have w := wit_of_sum_ne_zero (rowB (routed f g)) (N := J) (x := pairT i (pairT x y))
    (.impI (nz.wk.impE (e.wk.eqTrans Prf.hyp0)))
  have read := (Fubini.row_pt (Γ := Γ) (routed f g) i j (pairT x y)).eqTrans (routed_at f g i j x y)
  exact .andI w.andE₁ (.andI
    (Common.eq_of_eqb_ne (.impI (w.andE₂.wk.impE (read.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0)))))
    (.impI (w.andE₂.wk.impE (read.wk.eqTrans (mul_eq_zero_of_right Prf.hyp0)))))

theorem member_le (f g : PTm 2) {J x y i j : PTm n}
    (hj : Γ ⊢[PRAAx] lt j J) (same : Γ ⊢[PRAAx] inst2 g j y ≐ i) :
    Γ ⊢[PRAAx] le (inst2 f j x) (fiber f g J x y i) := by
  have e := (Fubini.row_pt (Γ := Γ) (routed f g) i j (pairT x y)).eqTrans
    ((routed_at f g i j x y).eqTrans ((congrMul (eqb_of_eq same) (.eqRefl _)).eqTrans (one_mul _)))
  exact le_congr e (fiber_sum f g J x y i).eqSymm (term_le_sum _ hj)

#print axioms member_spec
#print axioms member_le

end LeanProofs.IPRA.Foundations.NaturalHistogram
