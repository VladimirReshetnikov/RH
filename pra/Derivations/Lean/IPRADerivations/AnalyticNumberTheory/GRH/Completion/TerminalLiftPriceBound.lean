import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPower

/-! The rate used to pay a varying jet product need only dominate
it as a positive fraction. This keeps the variable-length induction
entirely in integer arithmetic. Real orders enter only at fixed
parameters and after the induction has concluded. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianStirlingMultiplicativeBoundsLog (constant_order)
open RationalArgmin (rationalLE_congr)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open TerminalLiftTuple (count count_le small)
open TerminalLiftProduct (upper lower)
open TerminalRateCeiling (under top bottom fits)
open TerminalRateProduct (product power)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

theorem spend {A B J : PTm n} {a z : ZT n}
    (hj : Γ ⊢[PRAAx] le one J)
    (p : Γ ⊢[PRAAx] under A B J a)
    (h : Γ ⊢[PRAAx] zle a z) :
    Γ ⊢[PRAAx] under A B J z := by
  have first (r : ZT n) : Γ ⊢[PRAAx] fstT (embed (normalize r J)) ≐ normalize r J :=
    (fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ hj))
  have step := constant_order (embed (normalize a J)) (embed (normalize z J))
    (rationalLE_congr (first a).eqSymm (first z).eqSymm (TerminalCrossCeiling.ordered J a z hj h))
  exact .andI p.andE₁ (order_trans _ _ _ _ _ _ p.andE₂ step)

private theorem clear (P Q C R U V A B T W : PTm n)
    (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le C R)
    (hm : Γ ⊢[PRAAx] le (U*B) (A*V))
    (hp : Γ ⊢[PRAAx] le (PTm.num 4*P*(R*R*A)*W) (T*(Q*B))) :
    Γ ⊢[PRAAx] le (PTm.num 4*(P*(C*C*U))*W) (T*(Q*V)) := by
  apply Common.mul_cancel_le hb
  have left := mul_le_mul_left (PTm.num 4*P*W) (Common.mul_le_mul (Common.mul_le_mul hc hc) hm)
  have right := mul_le_mul_left V hp
  exact le_trans (le_congr (by ipra_ring) (show Γ ⊢[PRAAx] _ ≐ V*(PTm.num 4*P*(R*R*A)*W)
    by ipra_ring) left) (le_congr (.eqRefl _) (by ipra_ring) right)

theorem majorant (I H x k P Q S J A B : PTm n) (a v w z : ZT n)
    (hj : Γ ⊢[PRAAx] le one J)
    (hc : Γ ⊢[PRAAx] small s.radix x k S)
    (hs : Γ ⊢[PRAAx] under S one J v)
    (hb : Γ ⊢[PRAAx] under P Q J a)
    (hm : Γ ⊢[PRAAx] le (upper s.num I k x*B) (A*lower s.den H k x))
    (hl : Γ ⊢[PRAAx] under A B J w)
    (hz : Γ ⊢[PRAAx] zle (total k (charge J a) v w) z) :
    Γ ⊢[PRAAx] s.price I H x k P Q (top J z) (bottom J z) := by
  have h := power k hj hs
  have p := product hj (four _ _ _ _ hj hb) (product hj (product hj h h) hl)
  have e := fits _ _ J z hj (spend hj p hz)
  ipra_rw [Order.pw_one_base k,one_mul one,one_mul B] at e
  exact clear _ _ _ _ _ _ _ _ _ _ hl.andE₁.andE₂ (count_le _ _ _ _ hc) hm e

#print axioms spend
#print axioms majorant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
