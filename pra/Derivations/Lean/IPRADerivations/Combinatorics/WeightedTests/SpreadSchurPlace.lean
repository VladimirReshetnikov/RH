import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.ProdLemmas

/-! # Multiplying Schur estimates over the places

The common scale factors acquire one copy per place. All four varying
factors remain inside products, so the bound also covers vanishing terms. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def place (u v x y M b B T j k : PTm n) :=
  le (pw (u*pw M (two*j*k)) two * pw x (j+k))
    (pw (v*pw B j*pw (pw b (num 13)) (j*k)*pw T k) two * pw y (j+k))

def places (U V X Y : PTm 2) (f z M b B T j k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    place (inst2 U (var 0) (Syn.shift z)) (inst2 V (var 0) (Syn.shift z))
      (inst2 X (var 0) (Syn.shift z)) (inst2 Y (var 0) (Syn.shift z))
      (Syn.shift M) (Syn.shift b) (Syn.shift B) (Syn.shift T) (Syn.shift j) (Syn.shift k))

ipra_subst place
ipra_subst places [Syn.subst_shift, Syn.shift_subst]

private theorem place_step {u v x y U V X Y f M b B T j k : PTm n}
    (ih : Γ ⊢[PRAAx] le (pw (u*pw M (two*j*k*f)) two * pw x (j+k))
      (pw (v*pw B (j*f)*pw (pw b (num 13)) (j*k*f)*pw T (k*f)) two * pw y (j+k)))
    (p : Γ ⊢[PRAAx] place U V X Y M b B T j k) :
    Γ ⊢[PRAAx] le (pw (u*U*pw M (two*j*k*succ f)) two * pw (x*X) (j+k))
      (pw (v*V*pw B (j*succ f)*pw (pw b (num 13)) (j*k*succ f)*pw T (k*succ f)) two *
        pw (y*Y) (j+k)) := by
  unfold place at p
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (Common.mul_le_mul ih p)

theorem place_product {U V X Y : PTm 2} {f z M b B T j k : PTm n}
    (h : Γ ⊢[PRAAx] places U V X Y f z M b B T j k) :
    Γ ⊢[PRAAx] le (pw (ap2 (prodF U) f z*pw M (two*j*k*f)) two * pw (ap2 (prodF X) f z) (j+k))
      (pw (ap2 (prodF V) f z*pw B (j*f)*pw (pw b (num 13)) (j*k*f)*pw T (k*f)) two *
        pw (ap2 (prodF Y) f z) (j+k)) := by
  ipra_binduct_upto f
  · ipra_rw* [prod_zero]
    exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (le_refl one)
  · ipra_step [ih,hi]
    ipra_rw [prod_succ U,prod_succ V,prod_succ X,prod_succ Y]
    exact place_step ih (h.allOpen.wk2.impE hi)

#print axioms place_product

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
