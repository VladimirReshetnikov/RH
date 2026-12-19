import GRHArticle.ProgressionFree.IntegerBoundaryPrimeProduct
import GRHArticle.ProgressionFree.IntegerBoundaryPrimeSieve
import GRHArticle.ProgressionFree.IntegerBoundaryDensityBridge

/-!
# Numerical margin in the exchange of rational and integral ratio conventions

Use the finite Euler-product lower bound and the prime-square upper bound
at the same cutoff. The wheel estimate after the finite sieve yields a
slightly larger margin than the one printed in the article.
-/

namespace GRHArticle.ProgressionFree

private theorem margin_of_bounds {factor tail : ℝ}
    (lower : 6372823 / 10^8 ≤ factor)
    (upper : tail ≤ 15393623944 / 10^15 + 48 / 210^2 / 2495) :
    135206 / 10^9 < factor * integerExchangeGain - tail := by
  refine lt_of_lt_of_le ?_ (sub_le_sub (mul_le_mul_of_nonneg_right lower integerExchangeGain_pos.le) upper)
  norm_num [integerExchangeGain]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 600000 in
theorem integerBoundaryExchange_margin :
    (135206:ℝ)/10^9 < integerSmoothDensityFactor 6619 * integerExchangeGain - integerPrimeSquareTail 6619 := by
  with_reducible
    exact margin_of_bounds integerSmoothDensityFactor_6619_lower integerPrimeSquareTail_6619_upper

end GRHArticle.ProgressionFree
