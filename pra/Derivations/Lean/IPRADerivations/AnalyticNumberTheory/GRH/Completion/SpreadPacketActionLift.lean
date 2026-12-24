import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianRowSelector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRestrictedEnergy
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadTranslatedAction

/-! Lift a finite permutation of classes to the ambient row set. Each retained coordinate inside a class is unchanged, even when the class count and the number of coordinates are variable terms. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse bounded_left_inverse_at)
open SpreadRestriction (inclusion)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lift (r : PTm 2) : PTm 2 :=
  let K := fstT (var 1)
  inst2 r (quo (var 0) K) (sndT (var 1))*K + rem (var 0) K

theorem lift_at (r : PTm 2) (K z t : PTm n) :
    Γ ⊢[PRAAx] inst2 (lift r) t (pairT K z) ≐ inst2 r (quo t K) z*K+rem t K := by
  change Γ ⊢[PRAAx] Syn.subst ![t,pairT K z] (lift r) ≐ _
  simp only [lift,subst_inst2,subst_fstT,subst_sndT,quo,rem,subst_ap2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul,PTm.subst_add]
  ipra_pair_simp using [subst_inst2]

theorem coordinates (r : PTm 2) (K z t : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) :
    let i := inst2 (lift r) t (pairT K z)
    Γ ⊢[PRAAx] quo i K ≐ inst2 r (quo t K) z ⋏ rem i K ≐ rem t K := by
  dsimp only
  ipra_rw [lift_at r] using [quo,rem,subst_ap2]
  have p := Common.pos_of_one_le hk
  exact BlockSum.qr_block p (div_mod_at p).andE₂

theorem lift_bound (r : PTm 2) (K C z t : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] lt (inst2 r (quo t K) z) C) :
    Γ ⊢[PRAAx] lt (inst2 (lift r) t (pairT K z)) (K*C) :=
  lt_congr (lift_at _ _ _ _).eqSymm (mul_comm C K)
    (Order.mul_add_lt_mul h (div_mod_at (Common.pos_of_one_le hk)).andE₂)

theorem lift_inverse (r s : PTm 2) (K C z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] boundedLeftInverse r s C z) :
    Γ ⊢[PRAAx] inclusion (lift r) (lift s) (K*C) (K*C) (pairT K z) := by
  unfold inclusion
  ipra_enter [ht] with [hk,h] using [subst_boundedLeftInverse]
  ipra_scope t sh Δ shifting [K,C,z]
  have p := Common.pos_of_one_le hk
  have a := bounded_left_inverse_at _ _ _ _ _ h (Division.quo_lt_of_lt_mul p ht)
  have f := coordinates r K' z' t hk
  refine .andI (lift_bound _ _ _ _ _ hk a.andE₁) ((lift_at s _ _ _).eqTrans ?_)
  have b := (congrInst2 s f.andE₁ (.eqRefl _)).eqTrans a.andE₂
  exact (congrAdd (congrMul b (.eqRefl _)) f.andE₂).eqTrans
    ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans (div_mod_at p).andE₁.eqSymm)

#print axioms lift_at
#print axioms coordinates
#print axioms lift_bound
#print axioms lift_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
