import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnBlockLifts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftStages

/-! # A certificate of vanishing for one lower-right block

The length of the filtration and its parameters may depend on this
particular block. The existential step keeps them local to that block. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (kernelSteps subst_kernelSteps kernel_stages)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p N i S T d z K x y w : PTm n} {f : ZB} {H A V W C R : PTm 2}

def kernelCertificate (f : ZB) (H A V W C R : PTm 2) (p N i S T d z a : PTm n) :=
  let K := fstT (fstT a)
  let x := sndT (fstT a)
  let y := fstT (sndT a)
  let w := sndT (sndT a)
  le one K ⋏ kernelSteps H A V W C R p i d (monus N i) (pw p d) K x y w ⋏
    blockHeights f H p N i S T d K z x

def blockCase (f : ZB) (H A V W C R : PTm 2) (p N i S T d z : PTm n) :=
  blockVoid f p N i S T z ⋎
  Fm.ex (kernelCertificate f H A V W C R (Syn.shift p) (Syn.shift N) (Syn.shift i)
    (Syn.shift S) (Syn.shift T) (Syn.shift d) (Syn.shift z) (var 0))

ipra_subst kernelCertificate [subst_kernelSteps,subst_blockHeights]
ipra_subst blockCase [Syn.shift_subst,Syn.subst_shift,subst_blockVoid,subst_kernelCertificate]

theorem blockCase_of_kernel (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] kernelSteps H A V W C R p i d (monus N i) (pw p d) K x y w)
    (e : Γ ⊢[PRAAx] blockHeights f H p N i S T d K z x) :
    Γ ⊢[PRAAx] blockCase f H A V W C R p N i S T d z := by
  refine .orI₂ (.exI (pairT (pairT K x) (pairT y w)) ?_)
  simp only [subst_kernelCertificate,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  simp only [kernelCertificate]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair]
    using [subst_kernelSteps,subst_blockHeights]
  exact .andI hk (.andI h e)

theorem blockCase_zero (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] blockCase f H A V W C R p N i S T d z) :
    Γ ⊢[PRAAx] ZT.eq (blockSum f p N i S T z) (ZT.ofNat zero) := by
  unfold blockCase at h
  ipra_cases h as [off,on] with [hp,hd]
  · exact block_zero_of_void off
  ipra_rcases on as ⟨k⟩ with [hp,hd] using [ZT.subst_eq,ZT.subst_ofNat,subst_blockSum]
  exact block_zero_of_lifts hp hd k.andE₁ (kernel_stages hp k.andE₂.andE₁) k.andE₂.andE₂

#print axioms blockCase_of_kernel
#print axioms blockCase_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
