import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelFrame

/-! # Selecting a kernel frame of maximal width -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Search (mu search_found search_minimal)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d k A V : PTm n}

private def admitsColumns : PTm 2 :=
  let a := fstT (var 1)
  hasKernelFrame (fstT a) (fstT (sndT a)) (sndT (sndT a)) (var 0) (sndT (var 1))

def nullity (p m d A : PTm n) :=
  pred (mu admitsColumns (succ (succ d)) (pairT (shape p m d) A))

def kernelBasis (p m d A : PTm n) := chooseKernelFrame p m d (nullity p m d A) A

def maximalKernel (p m d k A V : PTm n) :=
  kernelFrame p m d k A V ⋏ hasKernelFrame p m d (succ k) A ≐ zero

ipra_subst nullity [mu,subst_shape,subst_ap2]
ipra_subst kernelBasis [subst_chooseKernelFrame,subst_nullity]
ipra_subst maximalKernel [subst_kernelFrame,subst_hasKernelFrame]

private theorem admitsColumns_at (p m d k A : PTm n) :
    Γ ⊢[PRAAx] inst2 admitsColumns k (pairT (shape p m d) A) ≐ hasKernelFrame p m d k A := by
  unfold shape
  ipra_eval [admitsColumns,subst_hasKernelFrame]

theorem nullity_spec (m d A : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] maximalKernel p m d (nullity p m d A) A (kernelBasis p m d A) := by
  have h := (admitsColumns_at _ _ _ _ _).eqTrans (hasKernelFrame_too_wide m d A hp)
  have a := (search_found h (le_refl _)).andE₂.andE₁
  let k := mu admitsColumns (succ (succ d)) (pairT (shape p m d) A)
  ipra_cases (zero_or_succ k) as [empty,pos] with [a,hp]
  · have z := (admitsColumns_at p m d zero A).eqTrans
      (hasKernelFrame_empty _ _ _ (le_trans Common.one_le_two hp))
    exact one_ne_zero _ (z.eqSymm.eqTrans ((congrInst2 admitsColumns empty.eqSymm (.eqRefl _)).eqTrans a))
  have lt := le_congr pos (.eqRefl _) (le_refl k)
  have v := search_minimal (f := admitsColumns) (x := pairT (shape p m d) A) lt
  refine .andI (kernelFrame_spec ?_) ((admitsColumns_at _ _ _ _ _).eqSymm.eqTrans
    ((congrInst2 admitsColumns pos.eqSymm (.eqRefl _)).eqTrans a))
  exact .orE (hasKernelFrame_cases _ _ _ _ _)
    (.botE _ (v.wk.impE ((admitsColumns_at _ _ _ _ _).eqTrans .hyp0))) .hyp0

theorem nullity_le (m d A : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (nullity p m d A) d := kernelFrame_width hp (nullity_spec _ _ _ hp).andE₁

#print axioms nullity_spec
#print axioms nullity_le

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
