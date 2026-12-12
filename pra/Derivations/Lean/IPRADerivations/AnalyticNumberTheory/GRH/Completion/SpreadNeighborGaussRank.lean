import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussAffine
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRadical
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussSeries

/-! A sufficient local rank and precision test at any conductor q.
The ambient box has q^d elements. A covering with q^r words pays
the exceptional shifts as soon as d−r ≥ 2f+7. No rank statement
for an actual integral form, especially at a bad prime, is assumed
to follow just from its dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rank_gap (q f d r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (gap : Γ ⊢[PRAAx] le (r+(two*f+num 7)) d) :
    Γ ⊢[PRAAx] le (two*pw q (f+num 3)*pw q (f+num 3)*pw q r) (pw q d) := by
  refine le_trans ?_ (pw_le_pw_exp (le_trans Common.one_le_two hq) gap)
  exact le_congr (by ipra_ring) (by ipra_pow_eq)
    (mul_le_mul_right (pw q (f+num 3)*pw q (f+num 3)*pw q r) hq)

theorem accuracy (N W C L : PTm n)
    (width : Γ ⊢[PRAAx] le (num 4*C*C*L) W) :
    Γ ⊢[PRAAx] le (two*C*C*(N*(L*W)+N*L*W)) (N*W*W) := by
  ipra_le 𝔞 N*𝔞 W*sl width

theorem Model.of_rank (A : Model) (U V F G : PTm 2) (q f d r H x L : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (gap : Γ ⊢[PRAAx] le (r+(two*f+num 7)) d)
    (volume : Γ ⊢[PRAAx] inst1 A.volume x ≐ pw q d) :
    let N := inst1 A.volume x
    let W := inst1 A.scale x
    let C := pw q (f+num 3)
    (Γ ⊢[PRAAx] inst1 A.error x ≐ N*(L*W)+N*L*W) →
    (Γ ⊢[PRAAx] le (num 4*C*C*L) W) →
    (Γ ⊢[PRAAx] le (N*W) H) →
    (Γ ⊢[PRAAx] translations A.T A.V N x) →
    (Γ ⊢[PRAAx] covers A.E U V N (pw q r) x) →
    (Γ ⊢[PRAAx] affine A.T A.E F G A.Z N x W (L*W) (N*L*W)) →
    (Γ ⊢[PRAAx] A.tests C H x) := by
  intro N W C error width denom perm cover fit
  have size : Γ ⊢[PRAAx] le (two*C*C*pw q r) N :=
    le_congr (.eqRefl _) volume.eqSymm (rank_gap q f d r hq gap)
  refine .orI₂ (.andI perm (.andI ?_ (.andI (rare _ _ _ _ _ _ _ cover size)
    (.andI ?_ denom))))
  · have bound := affine_bound _ _ _ _ _ _ _ _ _ _ fit
    ipra_rw [error] using [subst_derivative]
    exact bound
  · exact le_congr (congrMul (.eqRefl _) error.eqSymm) (.eqRefl _) (accuracy N W C L width)

#print axioms Model.of_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
