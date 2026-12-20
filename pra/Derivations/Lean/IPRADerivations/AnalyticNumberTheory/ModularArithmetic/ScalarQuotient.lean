import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse

/-! # Recovering a scalar from a product residue

To divide by d modulo p^h, first divide by the prime part of d
at the higher precision p^(h + v_p(d)). The remaining cofactor
is invertible at the requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq pw_pos')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Congruence modulo a*q gives congruent quotients by a modulo q. -/
theorem quotient_congr_mod_mul {a q x y : PTm k}
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (eq : Γ ⊢[PRAAx] rem x (a*q) ≐ rem y (a*q)) :
    Γ ⊢[PRAAx] rem (quo x a) q ≐ rem (quo y a) q := by
  have read (z : PTm k) : Γ ⊢[PRAAx] quo (rem z (a*q)) a ≐ rem (quo z a) q :=
    (div_mod_unique_at ha (Division.div_mod_mul (x := z) ha hq).andE₂
      (div_mod_at (x := z) ha).andE₂).andE₁
  exact (read x).eqSymm.eqTrans ((congrAp2 quoF eq (.eqRefl a)).eqTrans (read y))

#print axioms quotient_congr_mod_mul

def paidScalarQuotient (p h d Y : PTm k) : PTm k :=
  let a := pw p (val p d)
  let q := pw p h
  rem (quo Y a * inverseResidue (quo d a) q) q

theorem paid_scalar_quotient_cofactor (p h d Y : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    let q := pw p h
    let a := pw p (val p d)
    let u := quo d a
    Γ ⊢[PRAAx] rem (paidScalarQuotient p h d Y * u) q ≐ rem (quo Y a) q :=
  mul_cofactor_at_precision p h d (quo Y (pw p (val p d))) hp hd

/-- Any representative of the product at the higher precision suffices. -/
theorem paid_scalar_quotient_reads (p h d Y X : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    let a := pw p (val p d)
    let q := pw p h
    (Γ ⊢[PRAAx] rem (d*X) (a*q) ≐ rem Y (a*q)) →
    (Γ ⊢[PRAAx] paidScalarQuotient p h d Y ≐ rem X q) := by
  intro a q pay
  let u := quo d a
  let v := inverseResidue u q
  have ha := pw_pos' (prime_eq_succ_pred hp) (val p d)
  have hq := pw_pos' (prime_eq_succ_pred hp) h
  have div : Γ ⊢[PRAAx] quo (d*X) a ≐ u*X :=
    Division.quo_eq_mul ha ((congrMul (cof_eq hp.andE₁) (.eqRefl X)).eqTrans (mul_assoc a u X))
  have residue := (congrAp2 remF div (.eqRefl q)).eqSymm.eqTrans (quotient_congr_mod_mul ha hq pay)
  have inv := cofactor_inverse_at_precision p h d hp hd
  have reorder : Γ ⊢[PRAAx] (u*X)*v ≐ (v*u)*X := by ipra_ring
  exact (rem_mul_right_congr v hq residue).eqSymm.eqTrans
    ((congrAp2 remF reorder (.eqRefl q)).eqTrans
      ((rem_mul_right_congr X hq inv).eqTrans (congrAp2 remF (one_mul X) (.eqRefl q))))

#print axioms paid_scalar_quotient_cofactor
#print axioms paid_scalar_quotient_reads

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
