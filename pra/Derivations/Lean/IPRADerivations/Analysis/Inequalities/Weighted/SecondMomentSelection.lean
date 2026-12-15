import IPRADerivations.Analysis.Inequalities.Weighted.WeightedCauchySchwarz
import IPRADerivations.Foundations.ApproximateWitness
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.BinderTactics

/-!
# Choosing an element minimizing a score from second-moment bounds

General AM-GM / second-moment selection inequality (extracted from `GRH/`):
for target dimension `v`, current rank `r ≤ v`, full source dimension `d`,
subspace dimension `s ≤ d`, tolerance `A ≥ 1`, normalization `H ≥ 1`,
first-moment numerator `P`, second-moment numerator `V`, sum `S`, and finite
nonnegative score `q : PTm 2` scanned over `0, ..., N`, a second-moment upper bound
`v · V ≤ (N+1) · d² · A · (A+1) · H²`, a projection bound `P² ≤ r · (N+1) · V`,
a near-isometry bound `A · H · ∑_{j ≤ N} q(j, y) ≤ P + (N+1) · d · H`, and a domain
restriction ratio `16 J (2 A + 3) d ≤ (32 J + 3) A s` guarantee that the minimizing
index `argmin q N y` achieves a strictly controlled score `q(argmin q N y, y)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.SecondMomentSelection

open_ipra
open LeanProofs.IPRA.Analysis.WeightedCauchySchwarz (amgm2)
open LeanProofs.IPRA.Foundations.ApproximateWitness (argmin argmin_minimal subst_argmin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mean (v r d G A H P V : PTm n)
    (proj : Γ ⊢[PRAAx] le (P*P) (r*G*V))
    (moment : Γ ⊢[PRAAx] le (v*V) (G*d*d*A*(A+one)*H*H)) :
    Γ ⊢[PRAAx] le (two*(v*P)) ((r*A+v*(A+one))*(G*d*H)) := by
  have sq : Γ ⊢[PRAAx] le ((v*P)*(v*P)) ((r*A*(G*d*H))*(v*(A+one)*(G*d*H))) := by
    ipra_le 𝔞 v * 𝔞 v * sl proj + 𝔞 v * 𝔞 r * 𝔞 G * sl moment
  exact le_congr (.eqRefl _) (by ipra_ring) (amgm2 sq)

theorem preimage_sum (v r d G A H P V S : PTm n)
    (hH : Γ ⊢[PRAAx] le one H)
    (isometry : Γ ⊢[PRAAx] le (A*H*S) (P+G*d*H))
    (proj : Γ ⊢[PRAAx] le (P*P) (r*G*V))
    (moment : Γ ⊢[PRAAx] le (v*V) (G*d*d*A*(A+one)*H*H)) :
    Γ ⊢[PRAAx] le (two*A*v*S) (((v+r)*A+num 3*v)*(G*d)) := by
  have avg := mean v r d G A H P V proj moment
  exact Common.mul_cancel_le hH (by ipra_le 2 * 𝔞 v * sl isometry + sl avg)

/-- Restrict the domain using its dimension loss. The slack is
proportional to the product of missing rank and missing dimension. -/
theorem restrict (v r d s G A J S : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hr : Γ ⊢[PRAAx] le r v)
    (hs : Γ ⊢[PRAAx] le s d)
    (ratio : Γ ⊢[PRAAx] le (num 16*J*(two*A+num 3)*d) ((num 32*J+num 3)*A*s))
    (full : Γ ⊢[PRAAx] le (two*A*v*S) (((v+r)*A+num 3*v)*(G*d))) :
    Γ ⊢[PRAAx] le (num 32*J*v*S) ((num 16*J*(v+r)+num 3*v)*(G*s)) := by
  apply Common.mul_cancel_le hA
  ipra_le 16 * 𝔞 J * sl full + 𝔞 v * 𝔞 G * sl ratio +
    16 * 𝔞 A * 𝔞 J * 𝔞 G * sl hr * sl hs

theorem least_le_sum (q : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] le (succ N*inst2 q (argmin q N y) y) (ap2 (sumF q) (succ N) y) := by
  apply uniform_bound_le_sum
  ipra_enter [hi] using [subst_argmin]
  exact argmin_minimal q (Order.le_of_lt_succ hi)

theorem least_share (q : PTm 2) (N y v r d s A J H P V : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hH : Γ ⊢[PRAAx] le one H)
    (hr : Γ ⊢[PRAAx] le r v) (hs : Γ ⊢[PRAAx] le s d)
    (ratio : Γ ⊢[PRAAx] le (num 16*J*(two*A+num 3)*d) ((num 32*J+num 3)*A*s))
    (isometry : Γ ⊢[PRAAx] le (A*H*ap2 (sumF q) (succ N) y) (P+succ N*d*H))
    (proj : Γ ⊢[PRAAx] le (P*P) (r*succ N*V))
    (moment : Γ ⊢[PRAAx] le (v*V) (succ N*d*d*A*(A+one)*H*H)) :
    Γ ⊢[PRAAx] le (num 32*J*v*inst2 q (argmin q N y) y)
      ((num 16*J*(v+r)+num 3*v)*s) := by
  have full := preimage_sum v r d (succ N) A H P V _ hH isometry proj moment
  have avg := restrict v r d s (succ N) A J _ hA hr hs ratio full
  have lower := least_le_sum (Γ := Γ) q N y
  exact Common.mul_cancel_le (Common.one_le_succ N)
    (by ipra_le sl avg + 32 * 𝔞 J * 𝔞 v * sl lower)

#print axioms mean
#print axioms preimage_sum
#print axioms restrict
#print axioms least_le_sum
#print axioms least_share

end LeanProofs.IPRA.Analysis.SecondMomentSelection
