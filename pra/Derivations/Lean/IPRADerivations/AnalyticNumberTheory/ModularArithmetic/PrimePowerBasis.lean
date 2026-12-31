import IPRADerivations.Algebra.QuadraticMatrixInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerImage

/-! # Recovering a coordinate by tests on local basis vectors

The input column V is common to every prime. The forward matrix F,
the output Y and the inverse row R may all depend on p. Testing
the composite on the basis gives the required congruences for V. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftZ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basisParts (R F : QBody) (a b e : ZT n) (K M N t y z : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    QBody.basisRow R F (liftZ a) (liftZ b) (liftZ e) (primePart (var 0) (Syn.shift K))
      (Syn.shift M) (Syn.shift N) (var 0) (Syn.shift t) (Syn.shift y) (pairT (var 0) (Syn.shift z)))

def forwardParts (Y F V : QBody) (a b : ZT n) (K M N j x z w : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    QBody.presented Y F V (liftZ a) (liftZ b) (primePart (var 0) (Syn.shift K))
      (Syn.shift M) (Syn.shift N) (var 0) (Syn.shift j) (Syn.shift x)
      (pairT (var 0) (Syn.shift z)) (Syn.shift w))

theorem uniform_parts (R F : QBody) (a b e : ZT n) (K M N t y z : PTm n)
    (h : Γ ⊢[PRAAx] QBody.uniformRow R F a b e M N t y z) :
    Γ ⊢[PRAAx] basisParts R F a b e K M N t y z :=
  .allImpI (.impI (QBody.exact_basis R F _ _ _ _ _ _ _ _ _ _
    (part_positive _ _ Prf.hyp0) h.allOpen.wk2))

theorem basis_matches (R Y F V : QBody) (a b c e : ZT n) (K M N j t x y z w : PTm n)
    (ht : Γ ⊢[PRAAx] lt t N)
    (h : Γ ⊢[PRAAx] basisParts R F a b (c*e) K M N t y z)
    (g : Γ ⊢[PRAAx] forwardParts Y F V a b K M N j x z w) :
    Γ ⊢[PRAAx] matchesImage Y.re Y.im R.re R.im a b (scale c (scale e (V.cell t j w))) K M x y := by
  refine .allImpI (.impI ?_)
  ipra_scope p sh Δ
  have pos := part_positive (Γ := Δ) p (sh K) Prf.hyp0
  have d := QBody.basis_image R Y F V (liftZ a) (liftZ b) (liftZ (c*e))
    _ _ _ p (sh j) (sh t) (sh x) (sh y) (pairT p (sh z)) (sh w)
    pos (Order.shift_lt ht).wk.wk (h.allImpOpen.wk.impE Prf.hyp0) (g.allImpOpen.wk.impE Prf.hyp0)
  have m := QBody.scale_product (Γ := Δ) (liftZ c) (liftZ e) (V.cell (sh t) (sh j) (sh w))
  rw [show liftZ (c*e) = liftZ c * liftZ e from ZT.subst_mul _ _ _] at d
  have r := QBody.congr_trans (QBody.congr_of_eq pos m) d
  simp only [scale,liftZ,ZT.subst_mul,QBody.cell,QBody.val,ZB.subst_val,
    Syn.shift,subst_pairT] at r ⊢
  exact r

#print axioms uniform_parts
#print axioms basis_matches

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
