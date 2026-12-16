import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Foundations.GapDecision
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Bounding a signed sum by a sum of natural majorants -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs zabs_ofNat zabs_congr zabs_tri)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : ZB} {A : PTm 2} {i N x y : PTm n}

def majorizes (f : ZB) (A : PTm 2) (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (zabs (f.val (var 0) (Syn.shift x))) (inst2 A (var 0) (Syn.shift y)))

ipra_subst majorizes [Syn.shift_subst,Syn.subst_shift,subst_zabs,ZB.subst_val]

theorem majorizes_at (h : Γ ⊢[PRAAx] majorizes f A N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (zabs (f.val i x)) (inst2 A i y) := by
  ipra_elim h at i with [hi] using [majorizes,subst_zabs,ZB.subst_val]

theorem signed_size (h : Γ ⊢[PRAAx] majorizes f A N x y) :
    Γ ⊢[PRAAx] le (zabs (f.sum N x)) (ap2 (sumF A) N y) := by
  ipra_binduct_upto N using [subst_zabs,ZB.subst_sum]
  · have eq := (zabs_congr (Γ := Γ) (u := f.sum zero x) (v := ZT.ofNat zero)
      (by simp [ZB.toZ_sum_zero])).eqTrans (zabs_ofNat zero)
    exact le_congr eq.eqSymm (.eqRefl _) (zero_le _)
  · ipra_step [ih,hi] with [h] using [subst_majorizes,subst_zabs,ZB.subst_sum]
    exact le_trans (zabs_tri (ZB.toZ_sum_succ f _ _)) (le_congr (.eqRefl _)
      (sum_succ' _ _ _).eqSymm (le_trans (add_le_add_right _ ih) (add_le_add_left _ (majorizes_at h hi))))

#print axioms signed_size

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
