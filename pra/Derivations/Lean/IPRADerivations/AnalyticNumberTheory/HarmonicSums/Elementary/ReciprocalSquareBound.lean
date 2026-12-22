import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.Header

/-! # Summing a capped inverse square

If `0 ≤ uᵢ ≤ Y` and `(i+1)² uᵢ ≤ D ≤ m²Y`, then every finite
prefix sums to at most `2mY`. Once the length `N` reaches `m`,
keep the stronger inequality `N Σ uᵢ + D ≤ N · 2mY`. This leaves
enough room to add the next term without rounding any quotients. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalSquareBound

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT le_maxT_l maxT_eq_right subst_maxT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem short {N T m D Y : PTm n} (cap : Γ ⊢[PRAAx] le D (m*m*Y))
    (small : Γ ⊢[PRAAx] le N m) (size : Γ ⊢[PRAAx] le T (N*Y)) :
    Γ ⊢[PRAAx] le (maxT m N*T+D) (maxT m N*(two*(m*Y))) := by
  ipra_le 𝔞 (maxT m N)*sl size + 𝔞 (maxT m N*Y)*sl small + sl cap +
    𝔞 (m*Y)*sl (le_maxT_l m N)

private theorem advance {i T U r m D Y : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (cap : Γ ⊢[PRAAx] le D (m*m*Y))
    (ih : Γ ⊢[PRAAx] le T (i*Y) ⋏ le (maxT m i*T+D) (maxT m i*(two*(m*Y))))
    (step : Γ ⊢[PRAAx] U ≐ T+r)
    (row : Γ ⊢[PRAAx] le r Y ⋏ le (succ i*succ i*r) D) :
    Γ ⊢[PRAAx] le U (succ i*Y) ⋏
      le (maxT m (succ i)*U+D) (maxT m (succ i)*(two*(m*Y))) := by
  have size : Γ ⊢[PRAAx] le U (succ i*Y) := by
    ipra_le sl ih.andE₁ + sl row.andE₁ with -natEq step
  refine .andI size ?_
  ipra_cases (lt_or_le i m) as [small,large] with [hm,cap,ih,step,row,size]
  · exact short cap small size
  · have now := maxT_eq_right large
    have next := maxT_eq_right (le_trans large (le_succ_self i))
    have prev := le_congr (congrAdd (congrMul now (.eqRefl _)) (.eqRefl _))
      (congrMul now (.eqRefl _)) ih.andE₂
    refine le_congr (congrAdd (congrMul next.eqSymm (.eqRefl _)) (.eqRefl _))
      (congrMul next.eqSymm (.eqRefl _)) (Common.mul_cancel_le (le_trans hm large) ?_)
    ipra_le 𝔞 (succ i)*sl prev + sl row.andE₂ + 𝔞 (succ i*r) with
      -𝔞 (i*succ i)*natEq step

/-- A uniform bound through `m` and an inverse square bound from there
suffice for a total of at most `2mY`. The index starts at zero. -/
theorem sum_le (f : PTm 2) (z N m D Y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (cap : Γ ⊢[PRAAx] le D (m*m*Y))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift z)) (Syn.shift Y) ⋏
      le (succ (var 0)*succ (var 0)*inst2 f (var 0) (Syn.shift z)) (Syn.shift D))) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) N z) (two*(m*Y)) := by
  have inv : Γ ⊢[PRAAx] le (ap2 (sumF f) N z) (N*Y) ⋏
      le (maxT m N*ap2 (sumF f) N z+D) (maxT m N*(two*(m*Y))) := by
    ipra_induct_upto N (⟨le_QF _ _,le_QF _ _⟩) using [subst_maxT]
    · have base := le_congr (sum_zero (Γ := Γ) f z).eqSymm (.eqRefl _) (zero_le (zero*Y))
      exact .andI base (short cap (zero_le m) base)
    · ipra_step [ih,_hi] with [hm,cap] using [subst_maxT]
      exact advance hm cap ih (sum_succ' f _ _) rows.atBoundedStep
  exact Common.mul_cancel_le (le_trans hm (le_maxT_l m N))
    (le_trans (le_add_right _ _) inv.andE₂)

#print axioms sum_le

end LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalSquareBound
