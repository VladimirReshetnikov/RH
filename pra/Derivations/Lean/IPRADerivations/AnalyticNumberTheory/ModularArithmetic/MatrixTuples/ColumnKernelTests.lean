import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKernelCertificate
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnBlockTests

/-! # From kernel counts to the cancellation premise of the norm theorem

Only the case split and kernel data are required for each lower-right
block. The upper-right sum, the sum over all lower blocks, and the
transport to the original proper-prefix test are derived here. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p N i S d r z : PTm n} {f : ZB} {H A V W C R : PTm 2}

def kernelCases (f : ZB) (H A V W C R : PTm 2) (p N i S d z : PTm n) :=
  Fm.all (lt (var 0) (pw (pw (Syn.shift p) (monus (Syn.shift N) (Syn.shift i)))
      (monus (Syn.shift N) (Syn.shift i))) ⟶
    blockCase f H A V W C R (Syn.shift p) (Syn.shift N) (Syn.shift i) (Syn.shift S) (var 0)
      (Syn.shift d) (Syn.shift z))

def kernelTest (f : ZB) (H A V W C R : PTm 2) (p d r S z j : PTm n) :=
  stable p (d*r) S (d*j) ⋏
  kernelCases f H A V W C R p (d*r) (d*j) S d (inputs p (d*r) d S z)

def kernelTests (f : ZB) (H A V W C R : PTm 2) (p d r S z : PTm n) :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift r) ⟶
    kernelTest f H A V W C R (Syn.shift p) (Syn.shift d) (Syn.shift r)
      (Syn.shift S) (Syn.shift z) (var 0))

ipra_subst kernelCases [Syn.shift_subst,Syn.subst_shift,subst_blockCase]
ipra_subst kernelTest [subst_stable,subst_kernelCases,subst_inputs]
ipra_subst kernelTests [Syn.shift_subst,Syn.subst_shift,subst_kernelTest]

theorem blocks_of_kernels (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] kernelCases f H A V W C R p N i S d z) :
    Γ ⊢[PRAAx] blockCancellation f p N i S z := by
  unfold kernelCases at h
  unfold blockCancellation
  ipra_enter [ht] with [hp,hd] using [subst_blockSum]
  exact blockCase_zero hp hd (h.allOpen.wk.impE ht)

theorem proper_of_kernels (hf : Γ ⊢[PRAAx] field p (d*r)) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] kernelTests f H A V W C R p d r S z) :
    Γ ⊢[PRAAx] properCancellation f p d r S z := by
  have hp := hf.andE₁
  refine proper_of_blocks hf ?_
  unfold kernelTests at h
  unfold blockTests
  ipra_enter [hj1,hj] with [hp,hd] using [subst_blockTest]
  have a := (h.allOpen.wk.wk.impE hj1).impE hj
  exact .andI a.andE₁ (blocks_of_kernels hp hd a.andE₂)

#print axioms proper_of_kernels

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
