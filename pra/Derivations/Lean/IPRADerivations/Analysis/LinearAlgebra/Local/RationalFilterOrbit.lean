import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterLinearity
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledOrbitSum

/-! # Reading a scaled orbit sum through a finite filter

A filter that preserves the identity and kills the positive powers
below n keeps exactly the constant term of the n-term sum. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat subst_matAdd matAdd_congr_matEq matAdd_zero_right)
open RationalCyclicAction (power subst_power power_zero scale_power_succ)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_one scaleMat_congr_matEq)
open RationalSignedInteger (natCode subst_natCode)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def annihilates (E d A B P m n : PTm k) :=
  Fm.all (lt (var 0) (Syn.shift n) ⟶ le one (var 0) ⟶
    let D := Syn.shift d
    matEq (filtered (Syn.shift E) D (Syn.shift A) (Syn.shift B)
      (power (Syn.shift P) D (var 0)) (Syn.shift m)) (zeroMat D D) D D)

ipra_subst annihilates [subst_matEq,subst_filtered,subst_power,subst_zeroMat]

theorem annihilates_at {E d A B P m n i : PTm k}
    (kill : Γ ⊢[PRAAx] annihilates E d A B P m n)
    (hi : Γ ⊢[PRAAx] lt i n) (pos : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] matEq (filtered E d A B (power P d i) m) (zeroMat d d) d d := by
  ipra_elim kill at i with [hi,pos] using [annihilates,subst_matEq,subst_filtered,
    subst_power,subst_zeroMat]

private theorem orbit_read_step (E d A B P m r i : PTm k)
    (ih : Γ ⊢[PRAAx] matEq (filtered E d A B (scaledOrbit P d r (succ i)) m)
      (scaleMat (natCode (pw r i)) (identityMat d) d d) d d)
    (off : Γ ⊢[PRAAx] matEq (filtered E d A B (power P d (succ i)) m) (zeroMat d d) d d) :
    Γ ⊢[PRAAx] matEq (filtered E d A B (scaledOrbit P d r (succ (succ i))) m)
      (scaleMat (natCode (pw r (succ i))) (identityMat d) d d) d d := by
  ipra_rw [scaledOrbit_succ] using [subst_matEq,subst_filtered]
  refine matEq_trans (filtered_add E d A B _ _ m) ?_
  refine matEq_trans (matAdd_congr_matEq (filtered_scale E d A B _ _ m) off) ?_
  exact ipra_chain matEq_trans [
    matAdd_zero_right _ _ _,
    scaleMat_congr_matEq (rationalEq_refl (natCode r)) ih,
    matEq_symm (scale_power_succ r i (identityMat d) d d)]

private theorem orbit_read_prefix (E d A B P m r j : PTm k)
    (unit : Γ ⊢[PRAAx] matEq (filtered E d A B (identityMat d) m) (identityMat d) d d)
    (kill : Γ ⊢[PRAAx] annihilates E d A B P m (succ j)) :
    Γ ⊢[PRAAx] matEq (filtered E d A B (scaledOrbit P d r (succ j)) m)
      (scaleMat (natCode (pw r j)) (identityMat d) d d) d d := by
  ipra_binduct_upto j using [subst_matEq,subst_filtered,subst_scaledOrbit,subst_scaleMat,
    subst_natCode,pw,subst_identityMat]
  · have first : Γ ⊢[PRAAx] matEq (scaledOrbit P d r (succ zero)) (identityMat d) d d := by
      ipra_rw [scaledOrbit_succ,scaledOrbit_zero,power_zero] using
        [subst_matEq,subst_matAdd,subst_scaleMat]
      ipra_mat_expr
    ipra_rw [pw_zero] using [subst_matEq,subst_scaleMat,subst_natCode]
    exact ipra_chain matEq_trans [filtered_congr E A B m first,unit,
      matEq_symm (scaleMat_one (identityMat d) d d)]
  · ipra_step [ih,hi] with [kill] using [subst_matEq,subst_filtered,subst_scaledOrbit,
      subst_scaleMat,subst_natCode,pw,subst_identityMat,subst_annihilates]
    exact orbit_read_step _ _ _ _ _ _ _ _ ih
      (annihilates_at kill (Common.succ_le_succ hi) (Common.one_le_succ _))

theorem filtered_orbit (E d A B P m r n : PTm k)
    (hn : Γ ⊢[PRAAx] le one n)
    (unit : Γ ⊢[PRAAx] matEq (filtered E d A B (identityMat d) m) (identityMat d) d d)
    (kill : Γ ⊢[PRAAx] annihilates E d A B P m n) :
    Γ ⊢[PRAAx] matEq (filtered E d A B (scaledOrbit P d r n) m)
      (scaleMat (natCode (pw r (pred n))) (identityMat d) d d) d d := by
  have step := Common.pos_of_one_le hn
  ipra_rw [step] at kill using [subst_annihilates]
  have h := orbit_read_prefix E d A B P m r (pred n) unit kill
  ipra_rw [← step] at h using [subst_matEq,subst_filtered,subst_scaledOrbit]
  exact h

#print axioms subst_annihilates
#print axioms annihilates_at
#print axioms filtered_orbit

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
