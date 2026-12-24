import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitFactor
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiRange

/-! # A uniform estimate for the factors at positive twists

For e ≤ t, put K = (N+t+3)^6. Each copy of the Newton factor,
the constant 16 and the totient fit under 2^K. This gives a
single upper bound for the whole product range. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open BrunElementary (succ_le_two_pow)
open Totient (phi phi_le_self two_le_phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e t : PTm n}

def term (N e : PTm n) := num 16 * phi N * pw (twistFactor N e) two

ipra_subst term [phi,subst_twistFactor,pw,subst_ap2]

theorem term_bounds (hN : Γ ⊢[PRAAx] le (num 6) N)
    (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t) :
    Γ ⊢[PRAAx] le one (term N e) ⋏
      le (term N e) (pw two (num 4 * pw (N+t+num 3) (num 6))) := by
  let y := N+t+num 3
  let K := pw y (num 6)
  have bound := factor_bounds hN he
  have pos := le_trans Common.one_le_two (two_le_phi (le_trans (by ipra_le 3) hN))
  refine .andI (Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_pos) pos)
    (pw_one_le bound.andE₁ _)) ?_
  have fit : Γ ⊢[PRAAx] le N K := le_trans
    (le_trans (le_add_right _ _) (le_add_right _ _)) (le_base_pw (Common.one_le_succ _))
  have wide := le_trans (le_trans (le_succ_self N) (succ_le_two_pow N))
    (pw_le_pw_exp Common.one_le_two fit)
  have numFit : Γ ⊢[PRAAx] le (num 16) (pw two K) :=
    le_congr (pw_numeral 2 4) (.eqRefl _) (pw_le_pw_exp Common.one_le_two
      (le_trans (by ipra_le 2) (le_trans hN fit)))
  have size : Γ ⊢[PRAAx] le (twistFactor N e) (pw two K) :=
    le_trans bound.andE₂ (pw_le_pw_exp Common.one_le_two
      (pw_le_pw _ (add_le_add_right _ (add_le_add_left N het))))
  have pair := Common.mul_le_mul numFit (le_trans (phi_le_self N) wide)
  have eq := (congrMul (pw_add (Γ := Γ) two K K).eqSymm
    (pw_pow two K two)).eqTrans (pw_add two (K+K) (K*two)).eqSymm
  exact le_congr (.eqRefl _) (eq.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _)))
    (Common.mul_le_mul pair (pw_le_pw two size))

#print axioms term_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
