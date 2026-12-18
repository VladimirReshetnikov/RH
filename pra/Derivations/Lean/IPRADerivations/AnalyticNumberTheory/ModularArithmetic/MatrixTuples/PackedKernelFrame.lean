import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameBounds

/-! # Bounded search for independent columns in a rectangular kernel -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (wit one_ne_zero ex_cases ex_intro ex_elim)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d k A V : PTm n}

def kernelFrame (p m d k A V : PTm n) :=
  lt V (size p d k) ⋏ frameTest p d k V ≐ one ⋏ mul p m d k A V ≐ zero

private def testKernel : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT (fstT a)
  let m := sndT (fstT a)
  let d := fstT (sndT a)
  let k := sndT (sndT a)
  eqb (pairT (frameTest p d k (var 0)) (mul p m d k (sndT (var 1)) (var 0))) (pairT one zero)

def hasKernelFrame (p m d k A : PTm n) := exB testKernel (size p d k) (dims p m d k A)
def chooseKernelFrame (p m d k A : PTm n) := wit testKernel (size p d k) (dims p m d k A)

ipra_subst kernelFrame [subst_size,subst_frameTest,subst_mul]
ipra_subst hasKernelFrame [exB,allB,subst_size,subst_dims]
ipra_subst chooseKernelFrame [wit,Search.mu,subst_size,subst_dims,subst_ap2]

private theorem testKernel_at (p m d k A V : PTm n) :
    Γ ⊢[PRAAx] inst2 testKernel V (dims p m d k A) ≐
      eqb (pairT (frameTest p d k V) (mul p m d k A V)) (pairT one zero) := by
  unfold dims
  ipra_eval [testKernel,subst_eqb,subst_pairT,subst_frameTest,subst_mul]

theorem hasKernelFrame_of (h : Γ ⊢[PRAAx] kernelFrame p m d k A V) :
    Γ ⊢[PRAAx] hasKernelFrame p m d k A ≐ one := by
  have r := (testKernel_at _ _ _ _ _ _).eqTrans (eqb_of_eq (congrPairT h.andE₂.andE₁ h.andE₂.andE₂))
  exact ex_intro _ (.impI (one_ne_zero _ (r.wk.eqSymm.eqTrans .hyp0))) h.andE₁

theorem kernelFrame_spec (h : Γ ⊢[PRAAx] hasKernelFrame p m d k A ≐ one) :
    Γ ⊢[PRAAx] kernelFrame p m d k A (chooseKernelFrame p m d k A) := by
  have v := ex_elim _ h
  have e := eq_of_eqb_ne (.impI (v.andE₂.wk.impE ((testKernel_at _ _ _ _ _ _).eqTrans .hyp0)))
  exact .andI v.andE₁ (.andI ((fst_pair _ _).eqSymm.eqTrans ((congrFst e).eqTrans (fst_pair _ _)))
    ((snd_pair _ _).eqSymm.eqTrans ((congrSnd e).eqTrans (snd_pair _ _))))

theorem hasKernelFrame_cases (p m d k A : PTm n) :
    Γ ⊢[PRAAx] (hasKernelFrame p m d k A ≐ zero) ⋎ (hasKernelFrame p m d k A ≐ one) := ex_cases _ _ _

theorem hasKernelFrame_empty (m d A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] hasKernelFrame p m d zero A ≐ one :=
  hasKernelFrame_of (.andI (zero_lt _ _ hp) (.andI
    (frameTest_of (zero_lt _ _ hp) ((mul_zero _ _ _ _ hp).eqTrans (width_zero (unit_lt _ hp) (.eqRefl _)).eqSymm))
    (mul_zero _ _ _ _ hp)))

theorem kernelFrame_width (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] kernelFrame p m d k A V) :
    Γ ⊢[PRAAx] le k d := width_le_height hp (frameInverse_spec h.andE₂.andE₁).andE₂

theorem hasKernelFrame_too_wide (m d A : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] hasKernelFrame p m d (succ d) A ≐ zero := by
  ipra_cases (hasKernelFrame_cases p m d (succ d) A) as [off,on] with [hp]
  · exact off
  exact lt_irrefl _ _ (kernelFrame_width hp (kernelFrame_spec on))

#print axioms kernelFrame_spec
#print axioms hasKernelFrame_empty
#print axioms hasKernelFrame_too_wide

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
