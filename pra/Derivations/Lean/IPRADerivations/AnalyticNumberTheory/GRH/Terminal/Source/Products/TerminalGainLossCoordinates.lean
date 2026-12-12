import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.OrderTactics

/-! The two congruence classes with the larger local loss are charged
to their exact small quotient, as in the four-fibre harmonic bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainLossCoordinates

open_ipra
open LeanProofs.IPRA.Common (one_le_two pos_of_one_le succ_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact positive quotient of a number (v le 2p) divisible
by the number of lifts (m) lies between 1 and (p). -/
theorem coordinate (m v p : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) (hv : Γ ⊢[PRAAx] le one v)
    (hd : Γ ⊢[PRAAx] dvd m v) (small : Γ ⊢[PRAAx] le v (two*p)) :
    let c := quo v m
    Γ ⊢[PRAAx] le one c ⋏ le c p ⋏ (m*c ≐ v) ⋏ le (m*c) (two*p) := by
  intro c
  have mpos := pos_of_one_le (le_trans one_le_two hm)
  have div : Γ ⊢[PRAAx] dvd (succ (pred m)) v :=
    (congrAp2 remF (.eqRefl v) mpos).eqSymm.eqTrans hd
  have e : Γ ⊢[PRAAx] m*c ≐ v :=
    (congrMul mpos (congrAp2 quoF (.eqRefl v) mpos)).eqTrans (eq_of_dvd div).eqSymm
  have upper := le_congr e.eqSymm (.eqRefl _) small
  have hmV := le_congr mpos.eqSymm (.eqRefl _) (dvd_le div (pos_of_one_le hv))
  have lower : Γ ⊢[PRAAx] le one c :=
    Division.le_quo_of_mul_le mpos
      (le_congr (LeanProofs.IPRA.Common.mul_one_right m).eqSymm (.eqRefl _) hmV)
  have twice := le_trans (mul_le_mul_right c hm) upper
  exact .andI lower (.andI (mul_le_cancel_at (succ_pos one) twice) (.andI e upper))

/-- The congruence (mmid p+1) gives the source index plus one. -/
theorem plus_one (m p : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd m (succ p)) :
    let c := quo (succ p) m
    Γ ⊢[PRAAx] le one c ⋏ le c p ⋏ (m*c ≐ succ p) ⋏ le (m*c) (two*p) :=
  coordinate m (succ p) p hm (LeanProofs.IPRA.Common.one_le_succ p) hd (by ipra_le! with [hp])

/-- The congruence (mmid p-1) gives the source index minus one. -/
theorem minus_one (m p : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] dvd m (pred p)) :
    let c := quo (pred p) m
    Γ ⊢[PRAAx] le one c ⋏ le c p ⋏ (succ (m*c) ≐ p) ⋏ le (m*c) (two*p) := by
  intro c
  have ppos := pos_of_one_le (le_trans one_le_two hp)
  have hv : Γ ⊢[PRAAx] le one (pred p) :=
    le_of_add_le_add_right (le_congr (by ipra_ring) (ppos.eqTrans (succ_eq_add_one _)) hp)
  have less : Γ ⊢[PRAAx] le (pred p) p :=
    le_congr (.eqRefl _) ppos.eqSymm (le_succ_self _)
  have row := coordinate m (pred p) p hm hv hd (by ipra_le! with [less])
  exact .andI row.andE₁ (.andI row.andE₂.andE₁
    (.andI ((congrSucc row.andE₂.andE₂.andE₁).eqTrans ppos.eqSymm) row.andE₂.andE₂.andE₂))

#print axioms plus_one
#print axioms minus_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainLossCoordinates
