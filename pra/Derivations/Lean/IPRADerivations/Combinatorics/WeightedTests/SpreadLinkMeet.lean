import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkRange
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleFactors

/-! # The single-prime meet bound

Either prime pays for the level product up to one factor b.
Separating the unipotent factor in the identity amount allows any
multiplicity J to occur on both sides of the frame estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (factorModulus)
open SpreadLinkRatio (unipotent)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {b q p N k f ρ A J v s : PTm n}

theorem meet_level (side : Bool)
    (hq : Γ ⊢[PRAAx] interval b q) (hp : Γ ⊢[PRAAx] interval b p) :
    Γ ⊢[PRAAx] le (q*p) (b*pw (factorModulus side q p) two) := by
  have cap {a d : PTm n} (ha : Γ ⊢[PRAAx] interval b a) (hd : Γ ⊢[PRAAx] interval b d) :
      Γ ⊢[PRAAx] le a (b*d) :=
    le_trans ha.andE₂ (le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_left b hd.andE₁))
  cases side
  · exact le_congr (.eqRefl _) (by simp only [factorModulus, Bool.false_eq_true, if_false]; ipra_pow_eq)
      (mul_le_mul_left q (cap hp hq))
  exact le_congr (.eqRefl _) (by simp only [factorModulus, if_true]; ipra_pow_eq)
    (mul_le_mul_right p (cap hq hp))

theorem meet_price (side : Bool)
    (h : Γ ⊢[PRAAx] range b q p N k f ρ)
    (hv : Γ ⊢[PRAAx] le one v)
    (price : Γ ⊢[PRAAx] le (pw (pw b (num 5)) (k*f)*A) (pw (q*p) (k*f)*(v*(bessel q p k f ρ J*s)))) :
    let ℓ := factorModulus side q p
    let V := v*unipotent (q*p) f ρ k
    Γ ⊢[PRAAx] le two b ⋏ le (num 40) (k*f) ⋏ le one ℓ ⋏ le one V ⋏
      le (q*p) (b*pw ℓ two) ⋏ le (pw (pw b (num 5)) (k*f)*A) (pw (q*p) (k*f)*(V*(J*s))) := by
  intro ℓ V
  have hb : Γ ⊢[PRAAx] le two b := le_trans (by ipra_le!) (guards _ _ _ _ _ _ _ h).andE₁
  have win := h.andE₂.andE₂.andE₂.andE₂.andE₂
  have low := pw_one_le (le_trans Common.one_le_two hb) (num 10)
  have hq := le_trans low win.andE₁.andE₁
  have hp := le_trans low win.andE₂.andE₁
  have pos := Common.one_le_mul _ _ hq hp
  refine .andI hb (.andI (forty h) (.andI ?_ (.andI ?_ (.andI
    (meet_level side win.andE₁ win.andE₂) ?_))))
  · unfold ℓ
    cases side
    · exact hq
    · exact hp
  · exact Common.one_le_mul _ _ hv (pw_one_le pos _)
  exact le_congr (.eqRefl _) (by unfold V bessel; ipra_ring) price

#print axioms meet_level
#print axioms meet_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling
