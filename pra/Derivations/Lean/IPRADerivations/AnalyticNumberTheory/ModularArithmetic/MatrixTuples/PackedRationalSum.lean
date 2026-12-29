import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ResidueAddition
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalEntries

/-! # Packing zero matrices and sums over the local rationals -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (matAdd subst_matAdd matAdd_at zeroMat subst_zeroMat zeroMat_at)
open RationalMatrixAlgebra (integralRect subst_integralRect integralRect_at)
open RationalPrimeDivisibility

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B m d : PTm n}

theorem localPack_zero (k m d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] localPack p k m d (zeroMat m d) ≐ zero := by
  have h := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine ext h (localPack_lt _ _ _ _ hp) (zero_lt _ _ h) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,h] using [Fermat.subst_prime,subst_ap2,subst_entry,subst_localPack,
    subst_zeroMat]
  refine (localPack_at _ _ hp hi hj).eqTrans ?_
  ipra_rw [zeroMat_at _ _ _ _ hi hj] using [subst_scalarResidue]
  exact (scalar_residue_zero _ hp).eqTrans (GRH.coef_zero_word h _).eqSymm

theorem localPack_add (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m d) (hb : Γ ⊢[PRAAx] integralRect p B m d) :
    Γ ⊢[PRAAx] localPack p k m d (matAdd A B m d) ≐
      add (pw p k) m d (localPack p k m d A) (localPack p k m d B) := by
  have h := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine ext h (localPack_lt _ _ _ _ hp) (add_lt _ _ _ _ h) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,h,ha,hb] using [Fermat.subst_prime,subst_ap2,subst_entry,subst_localPack,
    subst_integralRect,subst_matAdd,subst_add]
  refine ipra_chain [localPack_at _ _ hp hi hj,?_,← add_at _ _ h hi hj]
  ipra_rw [matAdd_at _ _ _ _ _ _ hi hj] using [subst_scalarResidue]
  refine (Prf.eqTrans ?_ (congrAp2 remF (congrAdd (localPack_at _ _ hp hi hj)
    (localPack_at _ _ hp hi hj)) (.eqRefl _)).eqSymm)
  exact ipra_chain [← (Division.div_mod_of_lt (Common.pos_of_one_le h)
    (scalar_residue_lt _ _ _ hp)).andE₂,← scalar_residue_add _ _ _ _ hp
      (integralRect_at ha hi hj) (integralRect_at hb hi hj)]

#print axioms localPack_zero
#print axioms localPack_add

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
