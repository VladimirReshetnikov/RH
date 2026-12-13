import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalKernel

/-! For arbitrary signed nodes the degree-two interpolation determinant is singular exactly on the signed diagonals. The regular case computes a normalized inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameReciprocal (apart nameF nameData name_fast product_one)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameRingLaws (oneF)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedApartnessTransport (transport)
open TerminalVacuumJacobiSigmaKernelAddition (addition)
open TerminalVacuumJacobiSigmaKernelDeterminant (detF det det_name)
open TerminalVacuumJacobiSigmaDyadicKernel (same)
open TerminalVacuumJacobiSigmaDyadicDeterminant (singular)
open TerminalVacuumJacobiSigmaGlobalKernel (fibers)
open TerminalVacuumJacobiSigmaZeroSeparation (excludes_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def regular (B d H : PTm n) (a b x y : ZT n) :=
  apart detF (succ (TerminalVacuumJacobiSigmaGlobalKernel.height B d H a b x y))
    (det B d H x y a b)

def criterion (B d H : PTm n) (a b x y : ZT n) :=
  Fm.iff (singular B d H a b x y) (same B a b x y) ⋏
  Fm.iff (regular B d H a b x y) (neg (same B a b x y))

theorem classify (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] criterion B d H a b x y := by
  have h := TerminalVacuumJacobiSigmaGlobalKernel.classify B d H a b x y hB hd
  have eq := addition B d H x y a b hB hd
  have f := det_name B d H x y a b hB hd
  have e : Γ ⊢[PRAAx] Fm.iff (singular B d H a b x y) (same B a b x y) :=
    .andI (.impI (h.andE₁.andE₁.wk.impE (cross_trans _ _ _ _ _ _ eq.wk Prf.hyp0)))
      (.impI (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ eq.wk) (h.andE₁.andE₂.wk.impE Prf.hyp0)))
  exact .andI e (.andI (.impI (.impI ((excludes_zero _ _ _ zero f.wk.wk Prf.hyp1).impE
      (e.andE₂.wk.wk.impE Prf.hyp0))))
    (.impI (transport _ _ _ _ _ (h.andE₂.andE₂.andE₂.wk.impE Prf.hyp0) eq.wk)))

def inverse (B d H : PTm n) (a b x y : ZT n) :=
  nameData (succ (TerminalVacuumJacobiSigmaGlobalKernel.height B d H a b x y)) (det B d H x y a b)

def law (B d H : PTm n) (a b x y : ZT n) :=
  let D := det B d H x y a b
  let I := inverse B d H a b x y
  (le one B ⋏ le (num 5) d) ⟶ fibers B d H a b x y ⋏
    criterion B d H a b x y ⋏
    (neg (same B a b x y) ⟶ pointCN (nameF detF) I ⋏
      crossEquivalent (multiplyF detF (nameF detF)) oneF (multiplyData detF (nameF detF) D I) D)

theorem result (B d H : PTm n) (a b x y : ZT n) :
    Γ ⊢[PRAAx] law B d H a b x y := by
  let Δ := (le one B ⋏ le (num 5) d) :: Γ
  have h : Δ ⊢[PRAAx] le one B ⋏ le (num 5) d := Prf.hyp0
  have hB := h.andE₁
  have hd := h.andE₂
  have f := TerminalVacuumJacobiSigmaGlobalKernel.classify B d H a b x y hB hd
  have g := classify B d H a b x y hB hd
  have hn := det_name B d H x y a b hB hd
  refine .impI (.andI f (.andI g (.impI ?_)))
  have h : neg (same B a b x y) :: Δ ⊢[PRAAx] neg (same B a b x y) := Prf.hyp0
  have hi := g.andE₂.andE₂.wk.impE h
  exact .andI (name_fast _ _ _ hn.wk hi) (product_one _ _ _ hn.wk hi)

theorem fibers_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (law (var 0) (var 1) (var 2)
      ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ ⟨var 7,var 8⟩ ⟨var 9,var 10⟩) :=
  closeUniv 11 (result _ _ _ _ _ _ _)

#print axioms classify
#print axioms result
#print axioms fibers_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalDeterminant
