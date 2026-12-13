import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelCoincidence

/-! The two-point vanishing relation is reflexive, symmetric and transitive on every mesh. Transitivity uses the projective multiplier charts without making a zero-factor case split. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelEquivalence

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameRingLaws (zeroF multiply_zero_left multiply_zero_right multiply_commutative)
open GaussianNameReciprocal (apart)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaZeroAction (action charts)
open TerminalVacuumJacobiSigmaKernelCoincidence (coincident witnesses from_action criterion)
open TerminalVacuumJacobiSigmaZeroActionComposition (compose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reflexive (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] coincident B d H a b a b :=
  TerminalVacuumJacobiSigmaKernel.diagonal B d H zero a b hB hd

theorem symmetric (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] coincident B d H a b x y) :
    Γ ⊢[PRAAx] coincident B d H x y a b := by
  refine cross_trans _ _ _ _ _ _ (TerminalVacuumJacobiSigmaKernel.skew B d H x y a b hB hd) ?_
  unfold coincident at h
  ipra_name_ring with [h]

private theorem next (f : PR 2) (B d H R : PTm n) (a b x y u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y)
    (k : Γ ⊢[PRAAx] coincident B d H x y u v) :
    Γ ⊢[PRAAx] coincident B d H a b u v := by
  refine .orE (witnesses B d H x y u v hB hd k) ?_ ?_
  · exact from_action _ _ _ _ _ _ _ _ _ hB.wk hd.wk
      (TerminalVacuumJacobiSigmaZeroActionComposition.compose _ _ _ _ _ _ _ _ _ _ _ _ _
        hB.wk hd.wk h.wk Prf.hyp0)
  · exact from_action _ _ _ _ _ _ _ _ _ hB.wk hd.wk
      (TerminalVacuumJacobiSigmaZeroActionComposition.compose _ _ _ _ _ _ _ _ _ _ _ _ _
        hB.wk hd.wk h.wk Prf.hyp0)

theorem transitive (B d H : PTm n) (a b x y u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] coincident B d H a b x y)
    (k : Γ ⊢[PRAAx] coincident B d H x y u v) :
    Γ ⊢[PRAAx] coincident B d H a b u v :=
  .orE (witnesses B d H a b x y hB hd h)
    (next _ _ _ _ _ _ _ _ _ _ _ hB.wk hd.wk Prf.hyp0 k.wk)
    (next _ _ _ _ _ _ _ _ _ _ _ hB.wk hd.wk Prf.hyp0 k.wk)

#print axioms reflexive
#print axioms symmetric
#print axioms transitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelEquivalence
