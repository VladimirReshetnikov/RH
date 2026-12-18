import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedProjectors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedDifference

/-! # Tensor tuples containing a marked factor

Let A retain all allowed factors and C retain the marked ones. The first
marked place splits the accepted words into disjoint cases. The recursive
sum over these cases is the difference of two tensor powers, so its
dimension can be calculated from two single-place ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 3500

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq
  matAdd_zero_left zeroMat subst_zeroMat)
open RationalIndependentColumns (idempotent)
open RationalIdempotentBasis (rank)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq matKron_add_left matKron_add_right)
open RationalMatrixAlgebra
open RationalMatrixAverages (sub_of_sum)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel)
open RationalPositiveDefiniteEquivalence (symmetric_matSub)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C m : PTm n}

def aggregate (A C m f : PTm n) :=
  matSub (power A m f) (power (matSub A C m m) m f) (pw m f) (pw m f)

private def stepHit : PTm 3 :=
  let m := sndT (var 2)
  let A := fstT (fstT (var 2))
  let C := sndT (fstT (var 2))
  let d := pw m (var 0)
  let B := power (matSub A C m m) m (var 0)
  matAdd (matKron (var 1) A d d m m) (matKron B C d d m m) (d*m) (d*m)

def firstHit (A C m f : PTm n) :=
  ap2 (rec2 (zeroMat one one) stepHit) f (pairT (pairT A C) m)

ipra_subst aggregate [subst_matSub,subst_power,subst_ap2]
ipra_subst firstHit

theorem firstHit_zero (A C m : PTm n) :
    Γ ⊢[PRAAx] firstHit A C m zero ≐ zeroMat one one := by
  ipra_eval [firstHit,subst_zeroMat]

theorem firstHit_succ (A C m f : PTm n) :
    let d := pw m f
    let B := power (matSub A C m m) m f
    Γ ⊢[PRAAx] firstHit A C m (succ f) ≐
      matAdd (matKron (firstHit A C m f) A d d m m) (matKron B C d d m m) (d*m) (d*m) := by
  dsimp only
  ipra_eval [firstHit,stepHit,subst_matAdd,subst_matKron,subst_power,subst_matSub,subst_ap2]

private theorem extend {X Y Z d : PTm n} (A C m : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matAdd X Y d d) Z d d) :
    let B := matSub A C m m
    Γ ⊢[PRAAx] matEq (matAdd
      (matAdd (matKron X A d d m m) (matKron Y C d d m m) (d*m) (d*m))
      (matKron Y B d d m m) (d*m) (d*m)) (matKron Z A d d m m) (d*m) (d*m) := by
  intro B
  have parts := matEq_trans (matAdd_comm (Γ := Γ) C B m m) (matAdd_sub_cancel _ _ _ _)
  have right := matEq_trans (matEq_symm (matKron_add_right Y C B d d m m))
    (matKron_congr_matEq (matEq_refl _ _ _) parts)
  refine matEq_trans (matAdd_assoc _ _ _ _ _) (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ _ _) right) ?_)
  exact matEq_trans (matEq_symm (matKron_add_left _ _ _ _ _ _ _))
    (matKron_congr_matEq eq (matEq_refl _ _ _))

theorem firstHit_add (A C m f : PTm n) :
    let d := pw m f
    Γ ⊢[PRAAx] matEq (matAdd (firstHit A C m f) (power (matSub A C m m) m f) d d)
      (power A m f) d d := by
  dsimp only
  ipra_binduct f using [subst_matEq,subst_matAdd,subst_firstHit,subst_power,subst_matSub,subst_ap2]
  · ipra_rw [firstHit_zero,power_zero,power_zero,pw_zero] using [subst_matEq,subst_matAdd]
    exact matAdd_zero_left _ _ _
  · ipra_step [ih] using [subst_matEq,subst_matAdd,subst_firstHit,subst_power,subst_matSub,subst_ap2]
    ipra_rw [firstHit_succ,power_succ,power_succ,pw_succ] using [subst_matEq,subst_matAdd]
    exact extend _ _ _ ih

/-- The expansion holds without any projection hypotheses. -/
theorem firstHit_eq (A C m f : PTm n) :
    Γ ⊢[PRAAx] matEq (firstHit A C m f) (aggregate A C m f) (pw m f) (pw m f) :=
  sub_of_sum (firstHit_add A C m f)

theorem aggregate_nested (f : PTm n) (h : Γ ⊢[PRAAx] nested A C m) :
    Γ ⊢[PRAAx] nested (power A m f) (aggregate A C m f) (pw m f) :=
  nested_sub (nested_power f (nested_sub h))

theorem aggregate_idempotent (f : PTm n) (h : Γ ⊢[PRAAx] nested A C m) :
    Γ ⊢[PRAAx] idempotent (aggregate A C m f) (pw m f) :=
  (aggregate_nested f h).andE₂.andE₁

theorem aggregate_symmetric (f : PTm n)
    (a : Γ ⊢[PRAAx] symmetric A m) (c : Γ ⊢[PRAAx] symmetric C m) :
    Γ ⊢[PRAAx] symmetric (aggregate A C m f) (pw m f) :=
  symmetric_matSub _ _ _ (power_symmetric f a) (power_symmetric f (symmetric_matSub _ _ _ a c))

theorem aggregate_rank_add (f : PTm n) (h : Γ ⊢[PRAAx] nested A C m) :
    Γ ⊢[PRAAx] rank (aggregate A C m f) (pw m f) + pw (monus (rank A m) (rank C m)) f ≐
      pw (rank A m) f := by
  have e := rank_split (nested_power f (nested_sub h))
  have b := (rank_power (Γ := Γ) (matSub A C m m) m f).eqTrans
    (congrAp2 powF (.eqRefl f) (rank_difference h))
  exact (congrAdd (.eqRefl _) b.eqSymm).eqTrans (e.eqTrans (rank_power A m f))

theorem aggregate_rank (f : PTm n) (h : Γ ⊢[PRAAx] nested A C m) :
    Γ ⊢[PRAAx] rank (aggregate A C m f) (pw m f) ≐
      monus (pw (rank A m) f) (pw (monus (rank A m) (rank C m)) f) :=
  (Common.monus_of_eq ((aggregate_rank_add f h).eqSymm.eqTrans (add_comm _ _))).eqSymm

#print axioms firstHit_eq
#print axioms aggregate_idempotent
#print axioms aggregate_symmetric
#print axioms aggregate_rank

end LeanProofs.IPRA.Analysis.RationalTensorPower
