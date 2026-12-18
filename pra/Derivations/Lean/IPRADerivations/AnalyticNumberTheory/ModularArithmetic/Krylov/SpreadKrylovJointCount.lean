import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovJointInject

/-! Count the whole fixed first-vector family in one use of
pigeonhole. No enumeration of the distinct covectors or bounds
on the sizes of a partition are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jointBody (R : PTm 3) (b W A : PTm 2) : PTm 2 :=
  let X := var 1
  joint R b W A (fstT (fstT X)) (sndT (fstT X)) (fstT (sndT X)) (sndT (sndT X)) (var 0)

theorem joint_at (R : PTm 3) (b W A : PTm 2) (p r k z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (jointBody R b W A) i (args p r k z) ≐ joint R b W A p r k z i := by
  unfold args
  ipra_eval [jointBody,subst_joint]

theorem joint_range (R : PTm 3) (b W A : PTm 2) (p r k z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] Permutation.rangeAll (jointBody R b W A) (room p r k) (args p r k z) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [hp] using [subst_args,subst_room]
  exact lt_congr (joint_at _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) (joint_lt _ _ _ _ _ _ _ _ _ hp)

theorem cancel_probes (p r k B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] le (pw p (succ (r+r))*B) (room p r k)) :
    Γ ⊢[PRAAx] le B (pw p (k + (SpreadDualVolume.upper r k + k*k))) := by
  refine Common.mul_cancel_le (pw_one_le (le_trans Common.one_le_two hp) (succ (r+r)))
    (le_congr (.eqRefl _) ?_ a)
  unfold room capacity
  ipra_pow_eq

theorem count_joint (X R Y : PTm 3) (A b h d W ρ v c : PTm 2) (p r k z B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    let L := r+r
    let N := succ L+k
    (Γ ⊢[PRAAx] gcd (inst2 c L z) p ≐ one) → (Γ ⊢[PRAAx] vanishes c L z) →
    (Γ ⊢[PRAAx] reverseRows X A p N L z) → (Γ ⊢[PRAAx] columns X v p N L z) →
    (Γ ⊢[PRAAx] moments A v c p N L z) → (Γ ⊢[PRAAx] jointList R Y b h d W ρ v c p N L r z B) →
    (Γ ⊢[PRAAx] le B (pw p (k + (SpreadDualVolume.upper r k + k*k)))) := by
  intro L N unit hz hA hv hc l
  let i := phpI (jointBody R b W A) (room p r k) (args p r k z)
  let j := phpJ (jointBody R b W A) (room p r k) (args p r k z)
  ipra_rcases pigeonhole (joint_range R b W A p r k z hp) as ⟨hi,hj,e⟩
  have eq : Γ ⊢[PRAAx] joint R b W A p r k z i ≐ joint R b W A p r k z j :=
    (joint_at _ _ _ _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (joint_at _ _ _ _ _ _ _ _ _))
  refine cancel_probes _ _ _ _ hp ?_
  ipra_cases (lt_or_le (room p r k) (pw p (succ L)*B)) as [large,done]
    with [hp,unit,hz,hA,hv,hc,l,hi,hj,eq]
  · have ij := joint_injective X R Y A b h d W ρ v c p r k z B i j hp unit hz hA hv hc l hi
      (lt_of_le_of_lt hj large) eq
    exact lt_irrefl j _ (lt_congr ij (.eqRefl _) hi)
  · exact done

#print axioms count_joint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
