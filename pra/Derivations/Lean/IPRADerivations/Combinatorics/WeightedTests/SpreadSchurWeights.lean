import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurProduct
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurTranslate

/-! # Obtain one directional bound from the kernel and the translate count

Each of the at most I^k classes is split by its lattice addresses.
The lattice sum is bounded by a rational product u/w after scaling.
The same argument works for the direct and the reverse action. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M b j k f h d v A B U V I J m R D : PTm n}

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)

variable {tag addr W K : PTm 2} {N L z a p q X B₀ u w : PTm n}

theorem weights
    (tags : Γ ⊢[PRAAx] covers tag N (pw I k) z) (grid : Γ ⊢[PRAAx] covers addr N L a)
    (packing : Γ ⊢[PRAAx] bounded tag addr W K N (pw I k) L z a p q D B)
    (hd : Γ ⊢[PRAAx] le one D) (hw : Γ ⊢[PRAAx] le one w)
    (sum : Γ ⊢[PRAAx] le (w*ap2 (sumF K) L q) (A*u))
    (kernel : Γ ⊢[PRAAx] le (pw M (two*j*(k*f))*pw X (quo k two)*u)
      (w*pw B₀ (j*f)*pw (pw b (num 13)) (j*(k*f))))
    (cost : Γ ⊢[PRAAx] le (B*A*pw B₀ (j*f)) (U*d*D)) :
    Γ ⊢[PRAAx] massBound M b j k f X d U I (ap2 (sumF W) N p) := by
  have count := translate_of_fibers tags grid packing
  have total : Γ ⊢[PRAAx] le (D*w*ap2 (sumF W) N p) (pw I k*B*A*u) := by
    refine le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left w count)) ?_
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (pw I k*B) sum)
  unfold massBound
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hd hw)
  refine le_trans (le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_left (pw M (two*j*(k*f))*pw X (quo k two)) total)) ?_
  refine le_trans (le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_left (pw I k*B*A) kernel)) ?_
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_right (pw I k*w*pw (pw b (num 13)) (j*(k*f))) cost)

#print axioms weights

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
