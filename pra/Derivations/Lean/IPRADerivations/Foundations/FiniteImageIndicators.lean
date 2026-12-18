import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.Permutation
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.SingleIndexSums

/-! # Counting the image of a finite injection

The target indicator need only distinguish hits from misses. Count
the incidence matrix by rows and columns to avoid choosing an inverse. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FiniteImageIndicators

open_ipra
open LeanProofs.IPRA.Permutation (mB inst3_mB)
open SingleIndexSums (sum_supported_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A F : PTm 2} {M N x y i j : PTm n}

def misses (A : PTm 2) (M x j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ neg (inst2 A (var 0) (Syn.shift x) ≐ Syn.shift j))

def indicator (A : PTm 2) (M x j a : PTm n) :=
  (a ≐ zero ⋏ misses A M x j) ⋎ (a ≐ one ⋏ neg (misses A M x j))

def separates (A : PTm 2) (M x i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    inst2 A (Syn.shift i) (Syn.shift x) ≐ inst2 A (var 0) (Syn.shift x) ⟶ Syn.shift i ≐ var 0)

def injection (A : PTm 2) (M N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    lt (inst2 A (var 0) (Syn.shift x)) (Syn.shift N) ⋏ separates A (Syn.shift M) (Syn.shift x) (var 0))

ipra_subst misses [Syn.shift_subst,Syn.subst_shift,subst_inst2]
ipra_subst indicator [subst_misses]
ipra_subst separates [Syn.shift_subst,Syn.subst_shift,subst_inst2]
ipra_subst injection [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_separates]

theorem injection_at (h : Γ ⊢[PRAAx] injection A M N x) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] lt (inst2 A i x) N ⋏ separates A M x i := by
  ipra_elim h at i with [hi] using [injection,subst_separates]

theorem row_at (A : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB (mB A)) j (pairT i x) ≐ eqb (inst2 A i x) j := by
  rw [inst2_rowB,inst3_mB]
  exact Common.congrEqb (congrInst2 A (fst_pair _ _) (snd_pair _ _)) (.eqRefl _)

theorem col_at (A : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (mB A)) i (pairT j x) ≐ eqb (inst2 A i x) j := by
  rw [inst2_colB,inst3_mB]
  exact Common.congrEqb (congrInst2 A (.eqRefl _) (snd_pair _ _)) (fst_pair _ _)

theorem row_one (h : Γ ⊢[PRAAx] lt (inst2 A i x) N) :
    Γ ⊢[PRAAx] inst2 (oB (mB A)) i (pairT N x) ≐ one := by
  refine (oB_at _ _ _ _).eqTrans ((sum_supported_at _ h ?_).eqTrans
    ((row_at _ _ _ _).eqTrans (eqb_of_eq (.eqRefl _))))
  ipra_enter [_hj,ne] using [subst_inst2]
  exact (row_at _ _ _ _).eqTrans (eqb_of_ne ne)

theorem col_one (h : Γ ⊢[PRAAx] injection A M N x)
    (hi : Γ ⊢[PRAAx] lt i M) (e : Γ ⊢[PRAAx] inst2 A i x ≐ j) :
    Γ ⊢[PRAAx] inst2 (pB (mB A)) j (pairT M x) ≐ one := by
  refine (pB_at _ _ _ _).eqTrans ((sum_supported_at _ hi ?_).eqTrans
    ((col_at _ _ _ _).eqTrans (eqb_of_eq e)))
  have a := (injection_at h hi).andE₂
  ipra_enter [hk,ne] with [e]
  refine (col_at _ _ _ _).eqTrans (eqb_of_ne (.impI ?_))
  exact ne.wk.impE ((a.allOpen.wk2.impE hk).wk.impE (e.wk.eqTrans Prf.hyp0.eqSymm))

theorem col_zero (v : Γ ⊢[PRAAx] misses A M x j) :
    Γ ⊢[PRAAx] inst2 (pB (mB A)) j (pairT M x) ≐ zero := by
  refine (pB_at _ _ _ _).eqTrans (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [hi]
  exact (col_at _ _ _ _).eqTrans (eqb_of_ne (v.allOpen.wk.impE hi))

theorem missed (h : Γ ⊢[PRAAx] injection A M N x)
    (bad : Γ ⊢[PRAAx] neg (inst2 (pB (mB A)) j (pairT M x) ≐ one)) :
    Γ ⊢[PRAAx] misses A M x j := by
  unfold misses
  ipra_enter [hi] with [h,bad] using [subst_injection]
  exact .impI (bad.wk.impE (col_one h.wk hi.wk .hyp0))

theorem col_value (h : Γ ⊢[PRAAx] injection A M N x) {a : PTm n}
    (v : Γ ⊢[PRAAx] indicator A M x j a) :
    Γ ⊢[PRAAx] inst2 (pB (mB A)) j (pairT M x) ≐ a := by
  ipra_cases v as [no,yes] with [h]
  · exact (col_zero no.andE₂).eqTrans no.andE₁.eqSymm
  refine Prf.eqTrans ?_ yes.andE₁.eqSymm
  ipra_cases (eq_or_ne (inst2 (pB (mB A)) j (pairT M x)) one) as [ok,bad] with [h,yes]
  · exact ok
  exact .botE _ (yes.andE₂.impE (missed h bad))

theorem sum_image (h : Γ ⊢[PRAAx] injection A M N x)
    (v : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      indicator A (Syn.shift M) (Syn.shift x) (var 0) (inst2 F (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ap2 (sumF F) N y ≐ M := by
  refine Prf.eqSymm ((sum_one_body M x).eqSymm.eqTrans (Prf.eqTrans ?_
    ((fubini (mB A) M N x).eqTrans ?_)))
  · refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] with [h] using [subst_injection]
    simp only [inst2,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    exact (row_one (injection_at h hi).andE₁).eqSymm
  · refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hj] with [h] using [subst_injection]
    exact col_value h (v.allOpen.wk.impE hj)

#print axioms sum_image

end LeanProofs.IPRA.Foundations.FiniteImageIndicators
