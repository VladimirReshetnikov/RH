import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexBound

/-! On a free product of cyclic orbits, count the full grid and
the interior grid indexing adjacent differences. The size hypotheses
are the cleared bounds f ≤ b and b^9 ≤ N−1 of the short-column
argument. Here N = z+2 is the auxiliary level prime, distinct from
the cutoff used to compute the weight base. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open LeanProofs.IPRA.Analysis.SpreadRamifiedDimension (index)
open SourceIndexEffectiveProduct (effectiveProduct)
open EffectiveIndexBound (scaleCost effective_product_pow_le_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.SpreadRamifiedDimension (count subst_count exact_ratio small dimensions)

theorem index_bound (c z f b X d q m a R t : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hf : Γ ⊢[PRAAx] le f b)
    (level : Γ ⊢[PRAAx] le (pw b (num 9)) (succ z))
    (scale : Γ ⊢[PRAAx] le (two*scaleCost (succ (succ z)) X m a b) R) :
    Γ ⊢[PRAAx] le (pw (effectiveProduct (succ (succ z)) X d q m f a b (count c (succ z) f)) t)
      (pw two (t*(count c z f*(f*R)))) := by
  have size : Γ ⊢[PRAAx] le (two*f) (succ z) :=
    le_trans (Common.mul_le_mul hb hf) (le_trans
      (le_congr (Common.pw_two b) (.eqRefl _)
        (pw_le_pw_exp (le_trans Common.one_le_two hb) (by ipra_le!))) level)
  exact effective_product_pow_le_budget _ _ _ _ _ _ _ _ _ _ _ _ scale
    (index _ _ _ _ (exact_ratio c z f) size)

#print axioms index_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
