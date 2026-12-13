import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalApart

/-! On every signed mesh, two projective values coincide exactly on the two signed diagonals modulo periods. Else the kernel has an explicit apartness height. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameReciprocal (apart)
open TerminalVacuumJacobiSigmaKernel (kernel kernelF kernel_name)
open TerminalVacuumJacobiSigmaKernelCoincidence (coincident)
open TerminalVacuumJacobiSigmaKernelFiberLaw (choices)
open TerminalVacuumJacobiSigmaDyadicKernel (same)
open TerminalVacuumJacobiSigmaDyadicFibers (equal)
open TerminalVacuumJacobiSigmaNormalize (sigma_name)
open TerminalVacuumJacobiSigmaZeroSeparation (excludes_zero)
open GaussianNamedProductApartness (original_apart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def height (B d H : PTm n) (a b x y : ZT n) :=
  GaussianNamedProductApartness.height
    (TerminalVacuumJacobiSigmaGlobalApart.height B d H (x+a) (y+b))
    (TerminalVacuumJacobiSigmaGlobalApart.height B d H (x-a) (y-b))

def apartKernel (B d H : PTm n) (a b x y : ZT n) :=
  apart kernelF (height B d H a b x y) (kernel B d H x y a b)

theorem split (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] same B a b x y ⋎ apartKernel B d H a b x y := by
  have r := TerminalVacuumJacobiSigmaGlobalApart.decide B d H (x+a) (y+b) hB hd
  have s := TerminalVacuumJacobiSigmaGlobalApart.decide B d H (x-a) (y-b) hB hd
  refine .orE r (.orI₁ (.orI₁ Prf.hyp0)) (.orE s.wk (.orI₁ (.orI₂ Prf.hyp0)) (.orI₂ ?_))
  exact original_apart _ _ _ _ _ _ (sigma_name B d H (x+a) (y+b) hB.wk.wk hd.wk.wk)
    (sigma_name B d H (x-a) (y-b) hB.wk.wk hd.wk.wk) Prf.hyp1 Prf.hyp0

def fibers (B d H : PTm n) (a b x y : ZT n) :=
  Fm.iff (coincident B d H a b x y) (same B a b x y) ⋏
  Fm.iff (choices B d H a b x y) (same B a b x y) ⋏
  Fm.iff (apartKernel B d H a b x y) (neg (same B a b x y))

theorem classify (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] fibers B d H a b x y := by
  have h := split B d H a b x y hB hd
  have hf := kernel_name B d H x y a b hB hd
  have p := TerminalVacuumJacobiSigmaKernelFiberLaw.classify B d H a b x y hB hd
  have c : Γ ⊢[PRAAx] Fm.iff (coincident B d H a b x y) (same B a b x y) := by
    refine .andI (.impI (.orE h.wk Prf.hyp0 ?_)) (.impI (equal B d H a b x y hB.wk hd.wk Prf.hyp0))
    exact .botE _ ((excludes_zero _ _ _ zero hf.wk.wk Prf.hyp0).impE Prf.hyp1)
  refine .andI c (.andI (.andI (.impI (c.andE₁.wk.impE (p.andE₂.wk.impE Prf.hyp0)))
    (.impI (p.andE₁.wk.impE (c.andE₂.wk.impE Prf.hyp0)))) ?_)
  exact .andI (.impI (.impI ((excludes_zero _ _ _ zero hf.wk.wk Prf.hyp1).impE
    (c.andE₂.wk.wk.impE Prf.hyp0))))
    (.impI (.orE h.wk (.botE _ (Prf.hyp1.impE Prf.hyp0)) Prf.hyp0))

#print axioms split
#print axioms classify

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalKernel
