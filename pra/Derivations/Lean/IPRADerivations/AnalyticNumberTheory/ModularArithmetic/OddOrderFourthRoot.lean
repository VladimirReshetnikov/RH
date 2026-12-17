import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerPrecision
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Foundations.CrtCoprime

/-! # Fourth roots of elements of odd order, and lifting a unit congruence

`fourth_root_of_odd_order`: if `X^h ≡ 1` modulo `P` with `h = 1 + 2g` odd,
then `c = X^((g+1)²)` satisfies `c⁴ ≡ X` modulo `P`, because
`4(g+1)² = h(h+2) + 1`. No inverse and no iteration is used.

`teichmuller_lift_one`: if `X^m ≡ 1` modulo `p`, then
`X^(m·p^(K−1)) ≡ 1` modulo `p^K`.

`congruence_at_lower_power`: a congruence modulo `p^N` holds modulo `p^M`
for `M ≤ N`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A fourth root of an element whose order divides the odd number `h = 1 + 2g`. -/
theorem fourth_root_of_odd_order (X P h g : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (hh : Γ ⊢[PRAAx] h ≐ one + (g + g))
    (unit : Γ ⊢[PRAAx] rem (pw X h) P ≐ rem one P) :
    let c := pw X ((g + one) * (g + one))
    Γ ⊢[PRAAx] rem (c * c * (c * c)) P ≐ rem X P := by
  intro c
  let E := (g + one) * (g + one)
  have e1 : Γ ⊢[PRAAx] c * c * (c * c) ≐ pw X ((E + E) + (E + E)) :=
    ((pw_add X (E + E) (E + E)).eqTrans (congrMul (pw_add X E E) (pw_add X E E))).eqSymm
  have e2 : Γ ⊢[PRAAx] (E + E) + (E + E) ≐ h * (h + two) + one :=
    (by ipra_ring : Γ ⊢[PRAAx] ((g + one) * (g + one) + (g + one) * (g + one)) +
        ((g + one) * (g + one) + (g + one) * (g + one)) ≐
      (one + (g + g)) * ((one + (g + g)) + two) + one).eqTrans
      (congrAdd (congrMul hh (congrAdd hh (.eqRefl two))) (.eqRefl one)).eqSymm
  have e3 : Γ ⊢[PRAAx] pw X (h * (h + two) + one) ≐ pw (pw X h) (h + two) * X :=
    (pw_add X _ one).eqTrans (congrMul (pw_pow X h (h + two)).eqSymm (pw_one X))
  have e4 : Γ ⊢[PRAAx] rem (pw (pw X h) (h + two) * X) P ≐ rem (one * X) P :=
    rem_mul_congr2 hP ((Order.pw_rem_congr hP unit (h + two)).eqTrans
      (congrAp2 remF (Order.pw_one_base _) (.eqRefl P))) (.eqRefl (rem X P))
  exact (congrAp2 remF (e1.eqTrans ((congrAp2 powF e2 (.eqRefl X)).eqTrans e3)) (.eqRefl P)).eqTrans
    (e4.eqTrans (congrAp2 remF (one_mul X) (.eqRefl P)))

/-- A congruence to one modulo `p` becomes a congruence to one modulo `p^K` after raising to
the power `p^(K−1)`. -/
theorem teichmuller_lift_one (p K X m : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hK : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] rem (pw X m) p ≐ rem one p) :
    Γ ⊢[PRAAx] rem (pw X (m * pw p (pred K))) (pw p K) ≐ rem one (pw p K) := by
  have lift := teichmuller_congr p K (pw X m) one hp hK h
  unfold teichmullerPower at lift
  exact (congrAp2 remF (pw_pow X m (pw p (pred K))).eqSymm (.eqRefl _)).eqTrans
    (lift.eqTrans (congrAp2 remF (Order.pw_one_base _) (.eqRefl _)))

/-- A congruence modulo `p^N` holds modulo `p^M` for `M ≤ N`. -/
theorem congruence_at_lower_power (p M N a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hMN : Γ ⊢[PRAAx] le M N) (h : Γ ⊢[PRAAx] rem a (pw p N) ≐ rem b (pw p N)) :
    Γ ⊢[PRAAx] rem a (pw p M) ≐ rem b (pw p M) := by
  have hp1 := Common.pos_of_two_le hp
  have hM := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp) M)
  have hN := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp) N)
  have dv := Combinatorics.LegendreFact.pw_dvd_pw hp1 hMN
  exact (Foundations.CrtCoprime.remdvd hM hN dv).eqSymm.eqTrans
    ((congrAp2 remF h (.eqRefl _)).eqTrans (Foundations.CrtCoprime.remdvd hM hN dv))

#print axioms fourth_root_of_odd_order
#print axioms teichmuller_lift_one
#print axioms congruence_at_lower_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
