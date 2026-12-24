import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NaturalAffinePermutation
import IPRADerivations.Foundations.ChineseRemainder

/-! # Multiplicative reindexing with a second modulus

A unit permutes the interval modulo q. The weights may be compared
modulo a different positive integer M, including a higher power of q. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.NaturalAffinePermutation

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def along (f : PTm 2) : PTm 2 :=
  inst2 f (rem (fstT (var 1) * var 0) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

private theorem along_at (f : PTm 2) (v q i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (along f) i (pairT v (pairT q x)) ≐ inst2 f (rem (v*i) q) x := by
  ipra_eval! [along,subst_inst2,rem]

theorem rem_sum_eq_of_unit (f g : PTm 2) (x y : PTm n) {v q M : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hv : Γ ⊢[PRAAx] gcd v q ≐ one)
    (hm : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      rem (inst2 f (rem (Syn.shift v * var 0) (Syn.shift q)) (Syn.shift x)) (Syn.shift M) ≐
      rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) q x) M ≐ rem (ap2 (sumF g) q y) M := by
  have perm := sum_eq_of_affine f (along f) q zero v x (pairT v (pairT q x)) hq hv (by
    ipra_enter [_hi] using [subst_pairT]
    exact (congrInst2 f (rem_of_eq (zero_add _)) (.eqRefl _)).eqTrans (along_at _ _ _ _ _).eqSymm)
  refine (rem_of_eq perm).eqTrans (rem_sum_congr _ _ hm ?_)
  ipra_enter [hi] using [subst_pairT]
  exact (rem_of_eq (along_at _ _ _ _ _)).eqTrans (h.allOpen.wk.impE hi)

#print axioms rem_sum_eq_of_unit

end LeanProofs.IPRA.AnalyticNumberTheory.NaturalAffinePermutation
