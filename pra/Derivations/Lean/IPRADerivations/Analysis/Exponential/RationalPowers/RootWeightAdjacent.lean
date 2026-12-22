import IPRADerivations.Analysis.Exponential.RationalPowers.RootWeight
import IPRADerivations.Analysis.Inequalities.Weighted.WeightedAMGM

/-!
# Adjacent dyadic weights at exponents in (0, 1]

Weighted AM–GM compares the lower endpoint at `n` with the upper
endpoint at `n+1`. The estimate keeps the one-sided error needed
when subtracting a pole term from a principal-character prefix.
-/

set_option autoImplicit false
set_option maxHeartbeats 350000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealLeftWeight

open_ipra
open LeanProofs.IPRA.Analysis
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The successor of a rounded weight is always an upper root at a positive index. -/
theorem next_bound (K a b N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let w := rootWeight K a b N
    Γ ⊢[PRAAx] le (pw two (K*b)) (pw (succ w) b*pw N a) := by
  intro w
  refine (lt_or_eq_of_le (rw_le K a b N)).orE (le_of_lt (rw_spec_gt K a b N Prf.hyp0)) ?_
  let Δ := (w ≐ pw two K) :: Γ
  have upper : Δ ⊢[PRAAx] le (pw two K) (succ w) :=
    le_congr Prf.hyp0 (.eqRefl _) (le_succ_self w)
  have positive : Δ ⊢[PRAAx] le one (pw N a) := pw_one_le hN.wk a
  exact le_trans (le_congr (pw_pow two K b) (.eqRefl _) (pw_le_pw b upper))
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (pw (succ w) b) positive))

/-- After rounding, b n times the weight at n is at most
(b n + a) times the successor of the weight at n+1. -/
theorem adjacent (K a b N : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    let w := rootWeight K a b N
    let v := succ (rootWeight K a b (succ N))
    Γ ⊢[PRAAx] le (b*N*w) ((b*N+a)*v) := by
  intro w v
  let c := monus b a
  have hb := le_trans ha hab
  have ea := Common.pos_of_one_le ha
  have eb := eq_add_of_le hab
  have total : Γ ⊢[PRAAx] b ≐ succ (pred a+c) :=
    eb.eqTrans ((congrAdd ea (.eqRefl c)).eqTrans (succ_add (pred a) c))
  have round := le_trans (rw_spec_le K a b N hb) (next_bound K a b (succ N) (Common.one_le_succ N))
  have nSplit := (congrAp2 powF eb (.eqRefl N)).eqTrans (pw_add N a c)
  have vSplit := (congrAp2 powF eb (.eqRefl v)).eqTrans (pw_add v a c)
  have left : Γ ⊢[PRAAx] (pw w b*pw N a)*pw N c ≐ pw (N*w) b := by
    have e := natEq nSplit
    have f := natEq (pw_mul_bases (Γ := Γ) N w b)
    apply deriveNat
    ipra_simps
    rw [f,e]
    ring
  have right : Γ ⊢[PRAAx] (pw v b*pw (succ N) a)*pw N c ≐ pw (succ N*v) a*pw (N*v) c := by
    have e := natEq vSplit
    have f := natEq (pw_mul_bases (Γ := Γ) (succ N) v a)
    have g := natEq (pw_mul_bases (Γ := Γ) N v c)
    apply deriveNat
    ipra_simps
    rw [e,f,g]
    ring
  have powers := le_congr (left.eqTrans (congrAp2 powF total (.eqRefl (N*w))))
    (right.eqTrans (congrMul (congrAp2 powF ea (.eqRefl _)) (.eqRefl _))) (mul_le_mul_right (pw N c) round)
  have am := WeightedAMGM.mult_convex powers
  have out : Γ ⊢[PRAAx] succ (pred a)*(succ N*v)+c*(N*v) ≐ (b*N+a)*v := by
    have e := natEq eb
    have f := natEq ea
    apply deriveNat
    ipra_simps
    rw [← f,e]
    ring
  exact le_congr ((congrMul total.eqSymm (.eqRefl _)).eqTrans (by ipra_ring)) out am

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealLeftWeight
