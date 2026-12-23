import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling
import IPRADerivations.Foundations.SignedSums

/-! # Acting by a signed sum on a residue vector

Use the natural representative a + (M−1)b for a signed pair (a,b).
The representative respects addition literally. Its action on residue
vectors depends only on the signed value, even at modulus one. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (scalarVector subst_scalarVector scalar_residue_congr)
open HeckeColengthResidueAdd (sum_congr)
open HeckeColengthResidueVectorSumFold
  (residueVectorSumFold subst_residueVectorSumFold residue_vector_sum_fold_zero residue_vector_sum_fold_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u v : ZT n}

def signedLift (M : PTm n) (u : ZT n) := u.pos + pred M * u.neg

@[simp] theorem subst_signedLift {m : ℕ} (σ : Fin n → PTm m) (M : PTm n) (a : ZT n) :
    Syn.subst σ (signedLift M a) = signedLift (Syn.subst σ M) (a.subst σ) := by
  simp only [signedLift,PTm.subst_add,PTm.subst_mul,PTm.subst_pred,ZT.subst]

theorem signedLift_ofNat (M a : PTm n) : Γ ⊢[PRAAx] signedLift M (ZT.ofNat a) ≐ a :=
  (congrAdd (.eqRefl _) (mul_zero _)).eqTrans (add_zero _)

theorem signedLift_add (M : PTm n) (u v : ZT n) :
    Γ ⊢[PRAAx] signedLift M (u+v) ≐ signedLift M u + signedLift M v := by
  change Γ ⊢[PRAAx] u.pos + v.pos + pred M * (u.neg + v.neg) ≐
    u.pos + pred M * u.neg + (v.pos + pred M * v.neg)
  ipra_ring

theorem signedLift_scale (M : PTm n) (u : ZT n) (a : PTm n) :
    Γ ⊢[PRAAx] signedLift M (u * ZT.ofNat a) ≐ signedLift M u * a := by
  change Γ ⊢[PRAAx] u.pos*a + u.neg*zero + pred M * (u.pos*zero + u.neg*a) ≐
    (u.pos + pred M * u.neg) * a
  ipra_ring

theorem signedLift_residue (M : PTm n) (hM : Γ ⊢[PRAAx] le one M) (h : Γ ⊢[PRAAx] ZT.eq u v) :
    Γ ⊢[PRAAx] rem (signedLift M u) M ≐ rem (signedLift M v) M := by
  have a := (Common.pos_of_one_le hM).eqTrans (succ_eq_add_one _)
  refine Division.rem_eq_of_add_mul_eq (i := v.neg) (j := u.neg) ?_
  unfold ZT.eq at h
  ipra_lc [signedLift] natEq h + (𝔞 v.neg - 𝔞 u.neg) * natEq a

theorem signed_scalar_vector (M D V : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] ZT.eq u v) :
    Γ ⊢[PRAAx] scalarVector M D (signedLift M u) V ≐ scalarVector M D (signedLift M v) V :=
  scalar_residue_congr _ _ _ _ _ hM (signedLift_residue _ hM h)

theorem signedLift_sum_zero (F : ZB) (M x : PTm n) :
    Γ ⊢[PRAAx] signedLift M (F.sum zero x) ≐ zero :=
  (congrAdd (sum_zero F.pos x) (congrMul (.eqRefl _) (sum_zero F.neg x))).eqTrans
    (signedLift_ofNat M zero)

theorem signedLift_sum_succ (F : ZB) (M N x : PTm n) :
    Γ ⊢[PRAAx] signedLift M (F.sum (succ N) x) ≐
      signedLift M (F.sum N x) + signedLift M (F.val N x) :=
  (congrAdd (sum_succ' F.pos N x) (congrMul (.eqRefl _) (sum_succ' F.neg N x))).eqTrans
    (signedLift_add M (F.sum N x) (F.val N x))

theorem signed_residue_sum (F : ZB) (g : PTm 2) (M D V N x y : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 g (var 0) (Syn.shift y) ≐
      scalarVector (Syn.shift M) (Syn.shift D)
        (signedLift (Syn.shift M) (F.val (var 0) (Syn.shift x))) (Syn.shift V))) :
    Γ ⊢[PRAAx] residueVectorSumFold g M D N y ≐ scalarVector M D (signedLift M (F.sum N x)) V := by
  ipra_induct_upto N using [subst_residueVectorSumFold,subst_scalarVector,subst_signedLift,ZB.subst_sum]
  · ipra_rw [signedLift_sum_zero] using [subst_scalarVector]
    exact (residue_vector_sum_fold_zero _ _ _ _).eqTrans
      (scalar_vector_dvd _ _ _ _ hM (rem_zero _)).eqSymm
  ipra_step [ih,hi] with [hM] using [subst_residueVectorSumFold,subst_scalarVector,subst_signedLift,ZB.subst_sum]
  ipra_rw [signedLift_sum_succ] using [subst_scalarVector]
  exact (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans
    ((sum_congr _ _ ih (h.allOpen.wk2.impE hi)).eqTrans (scalar_add_vec _ _ _ _ _ hM).eqSymm)

#print axioms signedLift_residue
#print axioms signed_scalar_vector
#print axioms signed_residue_sum

end LeanProofs.IPRA.Algebra.FiniteAlgebra
