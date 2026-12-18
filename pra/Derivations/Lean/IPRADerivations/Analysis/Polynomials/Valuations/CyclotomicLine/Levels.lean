import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicLine.Specialization
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicTwists.Selection

/-!
# A common level for both specializations

The first level A is independent of the arity of the group ring
and its exponent. Use s₀·p^A as the arity bound of the final
specialization. This gives an input slope at most 1/p^A and a
final level at least A. Both levels can therefore be fixed before
choosing the group-ring elements.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (lt_pw)
open CyclotomicPowers (start_ge)
open CyclotomicTwists (denominator subst_denominator twice_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s₀ C : PTm n}

def arity (p s₀ C B : PTm n) := s₀*pw p (auxiliary p s₀ C B)
ipra_subst arity [subst_auxiliary]

def slopeDen (p s₀ C B : PTm n) := denominator (arity p s₀ C B) C
ipra_subst slopeDen [subst_denominator,subst_arity]

def finalLevel (p s₀ K M C B : PTm n) :=
  CyclotomicTwists.level p (arity p s₀ C B) K M C B
ipra_subst finalLevel [CyclotomicTwists.subst_level,subst_arity]

theorem arity_bound (s₀ C B : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le s₀ (arity p s₀ C B) := by
  unfold arity
  ipra_le 𝔞 s₀*sl (pw_one_le (le_trans Common.one_le_two hp) (auxiliary p s₀ C B))

theorem slope_bound (p B : PTm n) (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le (pw p (auxiliary p s₀ C B)) (slopeDen p s₀ C B) := by
  unfold slopeDen denominator arity
  ipra_le 𝔞 (pw p (auxiliary p s₀ C B))*sl (Common.one_le_mul _ _ (twice_pos hC) hs)

theorem auxiliary_le_final (K M B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le (auxiliary p s₀ C B) (finalLevel p s₀ K M C B) := by
  have r := le_trans (le_of_lt (lt_pw hp (auxiliary p s₀ C B))) (slope_bound p B hs hC)
  unfold finalLevel CyclotomicTwists.level CyclotomicMultivariate.orderBound CyclotomicPowers.bound
    PrimePowerGauss.limit
  refine le_trans (le_trans r (start_ge M _)) ?_
  exact le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ (pw_one_le Common.one_le_two _))

#print axioms arity_bound
#print axioms slope_bound
#print axioms auxiliary_le_final

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
