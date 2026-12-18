import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftRetraction

/-! # The final lift count is the number of intertwiners

This equality does not use primality, irreducibility or a dimension
formula. It uses only the coordinate chart of the lower block. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_eq_via)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)
open LeanProofs.IPRA.Foundations.FiniteFiberGrouping (sg_eqb)
open LeanProofs.IPRA.Combinatorics.FrameMoments (height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m d t k T B w z y : PTm n}
variable {U S E : PTm 2}

theorem lift_rank (U S : PTm 2) (p m d t k D B X w z : PTm n) :
    Γ ⊢[PRAAx] height (lifts upperLeft (lowerMap U S) upperRight) k
      (liftData p m d t (pw p d) (mapData p m d t D B w z)) X ≐
      rank (liftTest U S) (candidates p m d k) (liftArgs p m d t k D B X w z) := by
  refine (kernel_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hi] using [subst_trials,subst_mapData,subst_liftArgs]
  rw [inst2_sgB]
  ipra_scope i sh Δ shifting [p,m,d,t,k,D,B,X,w,z]
  have e := liftTest_at (Γ := Δ) U S p' m' d' t' k' D' B' X' w' z' i
  exact e.eqTrans ((Common.congrSg e).eqTrans (sg_eqb _ _)).eqSymm

theorem triangular_count (D X : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) (h : Γ ⊢[PRAAx] homCoordinates U S E p d t k T B w z y) :
    Γ ⊢[PRAAx] height (lifts upperLeft (lowerMap U S) upperRight) k
      (liftData p m d t (pw p d) (mapData p m d t D B w z)) X ≐
      homCount p N d (triangular p N m t D X T) B :=
  (lift_rank _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((rank_eq_via (lifts_retract _ _ hp hn h.andE₁) (intertwiners_retract _ _ hp hn h.andE₂)).eqTrans
      (homCount_rank _ _ _ _ _).eqSymm)

#print axioms triangular_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
