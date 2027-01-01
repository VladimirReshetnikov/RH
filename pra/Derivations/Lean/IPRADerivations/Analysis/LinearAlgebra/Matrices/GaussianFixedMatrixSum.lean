import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFixedTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixSumRight
import IPRADerivations.Foundations.BoundedInduction

/-! # Sums of linear maps between prescribed fixed spaces

The input and output spaces stay fixed while the summation index
varies. Each summand may have its own Gaussian scalar weight. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianFixedColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianKroneckerOperations (matZero rightMap_zero_left rightMap_zero_right)
open GaussianMatrixEnergy (matrixSum subst_matrixSum matrixSum_zero matrixSum_succ scaledBody scaledBody_at)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matAdd matAdd_congr rightMap_add_left rightMap_add_right)
open SpreadMatrixTrace (same pre post chain flip)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B P Q m k N x i : PTm n} {F : PTm 2}

theorem carries_of_same (e : Γ ⊢[PRAAx] same A B k m) (h : Γ ⊢[PRAAx] carries B P Q k m) :
    Γ ⊢[PRAAx] carries A P Q k m :=
  ipra_chain chain with flip [pre Q k (post P m e),h,← post P m e]

theorem carries_zero (P Q k m : PTm n) :
    Γ ⊢[PRAAx] carries (matZero k m) P Q k m := by
  have e := rightMap_zero_left (Γ := Γ) P k m m
  exact ipra_chain chain with flip [pre Q k e,rightMap_zero_right _ _ _ _,← e]

theorem carries_add (a : Γ ⊢[PRAAx] carries A P Q k m)
    (b : Γ ⊢[PRAAx] carries B P Q k m) :
    Γ ⊢[PRAAx] carries (matAdd A B k m) P Q k m := by
  have e := rightMap_add_left (Γ := Γ) A B P k m m
  exact ipra_chain chain with flip [pre Q k e,rightMap_add_right _ _ _ _ _ _,matAdd_congr a b,← e]

def eachCarries (F : PTm 2) (N x P Q k m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ carries (inst2 F (var 0) (Syn.shift x))
    (Syn.shift P) (Syn.shift Q) (Syn.shift k) (Syn.shift m))

ipra_subst eachCarries [subst_carries,subst_inst2]

theorem eachCarries_at (h : Γ ⊢[PRAAx] eachCarries F N x P Q k m)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] carries (inst2 F i x) P Q k m := by
  ipra_elim h at i with [hi] using [eachCarries,subst_carries,subst_inst2]

theorem carries_sum (h : Γ ⊢[PRAAx] eachCarries F N x P Q k m) :
    Γ ⊢[PRAAx] carries (matrixSum F N x k m) P Q k m := by
  ipra_binduct_upto N using [subst_carries,subst_matrixSum]
  · exact carries_of_same (matrixSum_zero _ _ _ _) (carries_zero _ _ _ _)
  · ipra_step [ih,hi] with [h] using [subst_carries,subst_matrixSum,subst_eachCarries]
    exact carries_of_same (matrixSum_succ _ _ _ _ _) (carries_add ih (eachCarries_at h hi))

theorem carries_weighted (H : PTm 2) (z : PTm n)
    (h : Γ ⊢[PRAAx] eachCarries F N x P Q k m) :
    Γ ⊢[PRAAx] carries (matrixSum (scaledBody F H) N (pairT (pairT z x) (pairT k m)) k m) P Q k m := by
  apply carries_sum
  unfold eachCarries
  ipra_enter [hi] with [h] using [subst_eachCarries,subst_carries,subst_inst2]
  ipra_rw [scaledBody_at] using [subst_carries]
  exact carries_scale _ (eachCarries_at h hi)

#print axioms carries_of_same
#print axioms carries_zero
#print axioms carries_add
#print axioms subst_eachCarries
#print axioms eachCarries_at
#print axioms carries_sum
#print axioms carries_weighted

end LeanProofs.IPRA.Analysis.GaussianFixedColumns
