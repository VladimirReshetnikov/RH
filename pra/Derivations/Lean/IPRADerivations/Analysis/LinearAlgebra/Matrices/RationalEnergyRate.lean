import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyDimension
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEnergyComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedSelection

/-! # The greedy rate follows from the energy inequalities

If at least half the source rank remains, the error terms cost at
most twelve units per retained direction. At base b with b^4 ≥ 2400
this gives the required inequality 199 a ≤ 200 v. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matSub subst_matSub subst_matTrace matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector selfAdjoint subst_selfAdjoint
  selfAdjoint_id rectMetricAdjoint subst_rectMetricAdjoint matrix_greedy_energy_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compare_rate {c d a s v : PTm n}
    (big : Γ ⊢[PRAAx] le (num 2400) c) (ord : Γ ⊢[PRAAx] le c d)
    (half : Γ ⊢[PRAAx] le s (two*a))
    (h : Γ ⊢[PRAAx] le (d*(c*a)) (c*(d*v+s)+d*(num 5*s))) :
    Γ ⊢[PRAAx] le (num 199*a) (num 200*v) := by
  have hc : Γ ⊢[PRAAx] le one c := le_trans (by ipra_le!) big
  have loss : Γ ⊢[PRAAx] le (c*a) (c*v+num 6*s) := by
    apply Common.mul_cancel_le (le_trans hc ord)
    ipra_le sl h + 𝔞 s * sl ord
  apply Common.mul_cancel_le hc
  ipra_le 200 * sl loss + 1200 * sl half + 𝔞 a * sl big

theorem projected_rate {G H P Q A m s a b v : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (hq : Γ ⊢[PRAAx] orthProjector H Q s)
    (tr : Γ ⊢[PRAAx] matTrace P m ≐ natCode v)
    (hb : Γ ⊢[PRAAx] le (num 1000) b) (half : Γ ⊢[PRAAx] le s (two*a))
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (first : Γ ⊢[PRAAx] retainedEnergy G H (matMul P (matMul A Q m s s) m m s) m s a b) :
    Γ ⊢[PRAAx] le (num 199*a) (num 200*v) := by
  have hb1 : Γ ⊢[PRAAx] le one b := le_trans (OrderTactics.one_le_num (by decide)) hb
  have big : Γ ⊢[PRAAx] le (num 2400) (pw b (num 4)) := by
    have h : Γ ⊢[PRAAx] le (num 2400) (b*b) := le_trans (by ipra_le!) (Common.mul_le_mul hb hb)
    exact le_trans (le_congr (.eqRefl _) (Common.pw_two _).eqSymm h) (pw_le_pw_exp hb1 (by ipra_le!))
  have fix := matEq_trans (matEq_symm (matMul_assoc P P (matMul A Q m s s) m m m s))
    (matMul_congr_left _ m m s pr.andE₁)
  have hi := target_energy_bound gs gp hs hp pr tr fix (projected_budget gs gp hs hp pr hq hb1 near)
  exact compare_rate big (pw_le_pw_exp hb1 (by ipra_le!)) half (RationalEnergyComparison.eliminate first hi)

#print axioms projected_rate

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
