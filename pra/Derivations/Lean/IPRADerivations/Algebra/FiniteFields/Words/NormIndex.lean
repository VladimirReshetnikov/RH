import IPRADerivations.Algebra.FiniteFields.Words.Orders

/-! # Norm exponents in a finite field

The geometric sum 1 + p + ⋯ + p^(d−1) is the index of the prime-field units.
Raising a generator to this power gives an element of order p−1.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H g : PTm n}

def normIndex (p d : PTm n) := ap2 (sumF (pw (var 1) (var 0))) d p

def fieldNorm (p d H a : PTm n) := power p d H a (normIndex p d)

ipra_subst normIndex
ipra_subst fieldNorm [subst_power,subst_normIndex]

theorem normIndex_zero (p : PTm n) : Γ ⊢[PRAAx] normIndex p zero ≐ zero := sum_zero _ _

theorem normIndex_succ (p d : PTm n) :
    Γ ⊢[PRAAx] normIndex p (succ d) ≐ normIndex p d + pw p d := by
  simpa [inst2,normIndex] using sum_succ' (pw (var 1) (var 0)) d p (Γ := Γ)

theorem normIndex_lower (hp : Γ ⊢[PRAAx] le one p) (d : PTm n) :
    Γ ⊢[PRAAx] le d (normIndex p d) := by
  ipra_induct d using [subst_normIndex]
  · exact zero_le _
  · ipra_step [ih] with [hp] using [subst_normIndex]
    ipra_rw [normIndex_succ] using [subst_normIndex]
    ipra_le! with [ih,pw_one_le hp (var 0)]

private theorem scale_step (hp : Γ ⊢[PRAAx] le one p)
    (ih : Γ ⊢[PRAAx] pw p d ≐ one + normIndex p d * monus p one) :
    Γ ⊢[PRAAx] pw p d * p ≐ one + (normIndex p d + pw p d) * monus p one := by
  ipra_lc natEq ih + 𝔞(pw p d) * natEq (eq_add_of_le hp)

theorem normIndex_scale (hp : Γ ⊢[PRAAx] le one p) (d : PTm n) :
    Γ ⊢[PRAAx] pw p d ≐ one + normIndex p d * monus p one := by
  ipra_induct d using [subst_normIndex]
  · ipra_rw [pw_zero,normIndex_zero,zero_mul,add_zero]
  · ipra_step [ih] with [hp] using [subst_normIndex]
    ipra_rw [pw_succ,normIndex_succ]
    exact scale_step hp ih

theorem normIndex_size (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] size p d ≐ normIndex p d * monus p one := by
  ipra_lc natEq (normIndex_scale (pos h) d) - natEq (cardinality h)

theorem norm_generator_order (h : Γ ⊢[PRAAx] valid p d H)
    (hg : Γ ⊢[PRAAx] generator p d H g) :
    Γ ⊢[PRAAx] order p d H (fieldNorm p d H g) ≐ monus p one :=
  order_factor h hg.andE₁ (le_trans h.andE₂.andE₁ (normIndex_lower (pos h) d))
    (Common.one_le_monus_of_lt _ _ (base h)) (hg.andE₂.eqTrans (normIndex_size h))

theorem norm_power (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] lt g (pw p d)) (i : PTm n) :
    Γ ⊢[PRAAx] fieldNorm p d H (power p d H g i) ≐ power p d H (fieldNorm p d H g) i := by
  unfold fieldNorm
  refine (power_mul h hg _ _).eqSymm.eqTrans ?_
  ipra_rw [mul_comm,power_mul h hg] using [subst_power]

#print axioms normIndex_lower
#print axioms normIndex_size
#print axioms norm_generator_order
#print axioms norm_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
