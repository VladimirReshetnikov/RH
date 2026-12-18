import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFirstHit
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.TupleCoverage

/-! # Codimension of the first-hit projector

Only single-factor data are needed. The allowed projector loses at
most E/p of a single factor, and the marked projector accounts for
at least 1/t. At scale K, the first loss is small for K*f*E ≤ p and
the second for t*u ≤ f with K ≤ 2^u. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalIndependentColumns (complement complement_count idempotent)
open RationalIdentityMetric (sym pivots)
open RationalIdempotentBasis (rank trace)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C m : PTm n}

private theorem count (h : Γ ⊢[PRAAx] idempotent A m) :
    Γ ⊢[PRAAx] rank (complement A m) m + rank A m ≐ m :=
  complement_count (identityMat m) A m _ (sym _) (pivots _) h (trace h)

private theorem gap (a b c m t : PTm n)
    (total : Γ ⊢[PRAAx] b+c ≐ a) (upper : Γ ⊢[PRAAx] le a m)
    (marked : Γ ⊢[PRAAx] le m (t*c)) :
    Γ ⊢[PRAAx] le (t*b+m) (t*m) := by
  ipra_rw [total.eqSymm] at upper
  ipra_le sl marked + 𝔞 t*sl upper

/-- Any space disjoint from the image of the aggregate satisfies the loss bound. -/
theorem aggregate_discarded (p E K t u f R : PTm n)
    (h : Γ ⊢[PRAAx] nested A C m)
    (hp : Γ ⊢[PRAAx] le one p) (ht : Γ ⊢[PRAAx] le one t)
    (lower : Γ ⊢[PRAAx] le (p*m) (p*rank A m+E*m))
    (marked : Γ ⊢[PRAAx] le m (t*rank C m))
    (level : Γ ⊢[PRAAx] le (K*f*E) p)
    (scale : Γ ⊢[PRAAx] le K (pw two u)) (places : Γ ⊢[PRAAx] le (t*u) f)
    (total : Γ ⊢[PRAAx] le (R+rank (aggregate A C m f) (pw m f)) (pw m f)) :
    Γ ⊢[PRAAx] le (K*R) (pw m f*two) := by
  let B := matSub A C m m
  have upper := le_congr (.eqRefl _) (count h.andE₁) (le_add_left _ _)
  have split := rank_split h
  have small := le_trans (le_congr (.eqRefl _) split (le_add_right _ _)) upper
  have e := rank_split (nested_power f (nested_sub h))
  have eq := (e.eqTrans (rank_power A m f)).eqSymm.eqTrans
    (congrAdd (.eqRefl _) (rank_power B m f))
  exact TupleCoverage.discarded p m (rank A m) (rank B m) E K t u f _ R hp ht upper small
    lower (gap _ _ _ _ _ split upper marked) level scale places
    (le_congr (.eqRefl _) eq (le_refl _)) total

theorem aggregate_loss (p E K t u f : PTm n)
    (h : Γ ⊢[PRAAx] nested A C m)
    (hp : Γ ⊢[PRAAx] le one p) (ht : Γ ⊢[PRAAx] le one t)
    (lower : Γ ⊢[PRAAx] le (p*m) (p*rank A m+E*m))
    (marked : Γ ⊢[PRAAx] le m (t*rank C m))
    (level : Γ ⊢[PRAAx] le (K*f*E) p)
    (scale : Γ ⊢[PRAAx] le K (pw two u)) (places : Γ ⊢[PRAAx] le (t*u) f) :
    let d := pw m f
    Γ ⊢[PRAAx] le (K*rank (complement (aggregate A C m f) d) d) (d*two) :=
  aggregate_discarded p E K t u f _ h hp ht lower marked level scale places
    (le_congr (.eqRefl _) (count (aggregate_idempotent f h)) (le_refl _))

#print axioms aggregate_discarded
#print axioms aggregate_loss

end LeanProofs.IPRA.Analysis.RationalTensorPower
