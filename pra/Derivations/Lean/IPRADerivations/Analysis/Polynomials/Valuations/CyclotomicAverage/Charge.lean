import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Pivot

/-!
# Summing the losses of one deflation

There are a points on the left and b on the right of a chosen
point in a grid of M=p^h points. The sum of the two loss sequences
and one unit at the chosen point is at most M·p(h+2)/((p−1)M).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (total total_le)
open PrimePowerGauss (denom subst_denom denom_pos lossBody loss_total)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h a b d : PTm n}

def rate (p h : PTm n) := valFin (p*(h+two)) (denom p h)
ipra_subst rate [subst_valFin,subst_denom]

def charge (p h : PTm n) := valNatMul (pw p h) (rate p h)
ipra_subst charge [subst_valNatMul,subst_rate]

theorem same_denominator (a b : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] valEq (valAdd (valFin a d) (valFin b d)) (valFin (a+b) d) :=
  valEq_trans (valAdd_valFin _ _ _ _ hd hd)
    (valEq_valFin _ _ _ _ (Common.one_le_mul _ _ hd hd) hd (by ipra_ring))

private theorem numerator (hp : Γ ⊢[PRAAx] le two p) (small : Γ ⊢[PRAAx] lt (a+b) (pw p h)) :
    Γ ⊢[PRAAx] le ((p*total p a + denom p h) + p*total p b) (pw p h * (p*(h+two))) := by
  have ha : Γ ⊢[PRAAx] lt a (pw p h) := by ipra_le sl small + sl (zero_le b)
  have hb : Γ ⊢[PRAAx] lt b (pw p h) := by ipra_le sl small + sl (zero_le a)
  have t : Γ ⊢[PRAAx] le (pred p) p := le_of_lt (Common.pred_lt (Common.pos_of_two_le hp))
  unfold denom
  ipra_le 𝔞 p*sl (total_le hp ha) + 𝔞 p*sl (total_le hp hb) +
    𝔞 (p*h)*sl (le_of_lt small) + 𝔞 (pw p h)*sl t + sl (zero_le (p*pw p h))

theorem loss_charge (hp : Γ ⊢[PRAAx] le two p) (small : Γ ⊢[PRAAx] lt (a+b) (pw p h)) :
    let z := pairT p (denom p h)
    Γ ⊢[PRAAx] valLE (valAdd (valAdd (valSum lossBody a z) (valFin one one))
      (valSum lossBody b z)) (charge p h) := by
  have hd := denom_pos h hp
  have e := valEq_valFin (Γ := Γ) one one (denom p h) (denom p h) (le_refl _) hd (by ipra_ring)
  have l := valEq_trans (valAdd_congr (loss_total p a hd) e) (same_denominator _ _ hd)
  have f := valEq_trans (valAdd_congr l (loss_total p b hd)) (same_denominator _ _ hd)
  exact valLE_trans f.andE₁ (valLE_trans (valLE_valFin _ _ _ _ hd hd
    (by ipra_le 𝔞 (denom p h)*sl (numerator hp small))) (valNatMul_valFin _ _ hd).andE₂)

#print axioms loss_charge

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
