import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFirstHit
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.TupleMonotonicity
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.TupleWeights

/-! # From individual lower weights to a bound on the discarded rank

There are a allowed labels and j marked allowed labels. An upper bound
c for the unmarked labels may count excluded labels as well. The two
projectors may have ranks larger than the estimates from these labels. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalIdempotentBasis (rank)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C m : PTm n}

theorem aggregate_weighted (a c j D w s R : PTm n)
    (h : Γ ⊢[PRAAx] nested A C m)
    (cover : Γ ⊢[PRAAx] le a (j+c))
    (all : Γ ⊢[PRAAx] le (m*(a*w)) (rank A m*D))
    (marked : Γ ⊢[PRAAx] le (m*(j*w)) (rank C m*D))
    (total : Γ ⊢[PRAAx] le (R+rank (aggregate A C m s) (pw m s)) (pw m s)) :
    Γ ⊢[PRAAx] le (R*pw D s+pw m s*(monus (pw a s) (pw c s)*pw w s)) (pw m s*pw D s) := by
  have e := rank_split (nested_power s (nested_sub h))
  have words := (congrAdd (.eqRefl _) (rank_power (Γ := Γ) (matSub A C m m) m s).eqSymm).eqTrans
    (e.eqTrans (rank_power A m s))
  exact TupleCoverage.weighted_discard _ _ _ _ _ _ _ _ _ _ _ _ cover all marked (rank_split h)
    words total

theorem aggregate_labels (p N M a c j s R K t u : PTm n)
    (h : Γ ⊢[PRAAx] nested A C m)
    (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] le N p)
    (ht : Γ ⊢[PRAAx] le one t) :
    let B := pw p N
    let w := monus p N
    let D := p*B
    (Γ ⊢[PRAAx] le a B) → (Γ ⊢[PRAAx] le c B) →
    (Γ ⊢[PRAAx] le (p*B) (p*a+(one+M+N)*B)) →
    (Γ ⊢[PRAAx] le (t*c+B) (t*B)) →
    (Γ ⊢[PRAAx] le a (j+c)) →
    (Γ ⊢[PRAAx] le (m*(a*w)) (rank A m*D)) →
    (Γ ⊢[PRAAx] le (m*(j*w)) (rank C m*D)) →
    (Γ ⊢[PRAAx] le (R+rank (aggregate A C m s) (pw m s)) (pw m s)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (K*K) (pw two u)) → (Γ ⊢[PRAAx] le (t*u) s) →
    (Γ ⊢[PRAAx] le (K*K*R) (pw m s*two)) := by
  intro B w D ha hc loss gap cover all marked total level scale places
  have fits := le_congr (Γ := Γ) (.eqRefl _) (add_comm _ _) (Common.le_add_monus (pw a s) (pw c s))
  exact TupleCoverage.labels_bound _ _ _ _ _ _ _ _ _ _ _ _ hp hn ht ha hc loss gap fits
    (aggregate_weighted _ _ _ _ _ _ _ h cover all marked total) level scale places

#print axioms aggregate_weighted
#print axioms aggregate_labels

end LeanProofs.IPRA.Analysis.RationalTensorPower
