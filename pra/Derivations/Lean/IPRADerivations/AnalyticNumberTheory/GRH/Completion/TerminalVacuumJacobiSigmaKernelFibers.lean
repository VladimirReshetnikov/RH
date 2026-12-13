import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelEquivalence

/-! If either sigma factor admits a finite reciprocal, projective coincidence detects vanishing of the opposite factor. Close to a lattice translate this gives an effective local test for point equality. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelFibers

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
open TerminalVacuumJacobiSigmaLatticeIsolation (near zero_iff anchor punctured)
open TerminalVacuumJacobiSigmaLatticeDistance (distance atPoint)
open TerminalVacuumJacobiSigmaZeroReflection (cancel)
open GaussianNamedProductApartness (original_apart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem at_difference (B d H k : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H (x+a) (y+b))) :
    Γ ⊢[PRAAx] Fm.iff (coincident B d H a b x y) (vanishes B d H (x-a) (y-b)) := by
  have p := sigma_name B d H (x+a) (y+b) hB hd
  have q := sigma_name B d H (x-a) (y-b) hB hd
  refine .andI (.impI ?_) (.impI ?_)
  · exact cancel _ _ _ _ _ q.wk p.wk ha.wk
      (cross_trans _ _ _ _ _ _ (multiply_commutative _ _ _ _ q.wk p.wk) Prf.hyp0)
  · exact cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross p.wk Prf.hyp0) (multiply_zero_right _ _ _ _)

theorem at_sum (B d H k : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H (x-a) (y-b))) :
    Γ ⊢[PRAAx] Fm.iff (coincident B d H a b x y) (vanishes B d H (x+a) (y+b)) := by
  have p := sigma_name B d H (x+a) (y+b) hB hd
  have q := sigma_name B d H (x-a) (y-b) hB hd
  refine .andI (.impI ?_) (.impI ?_)
  · exact cancel _ _ _ _ _ p.wk q.wk ha.wk Prf.hyp0
  · exact cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross Prf.hyp0 q.wk) (multiply_zero_left _ _ _ _)

theorem classify (B d H k : PTm n) (a b x y u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H (x+a) (y+b)))
    (hs : Γ ⊢[PRAAx] near B d H (x-a) (y-b) u v) :
    Γ ⊢[PRAAx] Fm.iff (charts B d H a b x y) (atPoint B (x-a) (y-b) u v) := by
  have p := criterion B d H a b x y hB hd
  have q := at_difference B d H k a b x y hB hd ha
  have z := zero_iff B d H (x-a) (y-b) u v hB hd hH hs
  exact .andI (.impI (z.andE₁.wk.impE (q.andE₁.wk.impE (p.andE₂.wk.impE Prf.hyp0))))
    (.impI (p.andE₁.wk.impE (q.andE₂.wk.impE (z.andE₂.wk.impE Prf.hyp0))))

theorem separated (B d H k : PTm n) (a b x y u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H (x+a) (y+b)))
    (hs : Γ ⊢[PRAAx] near B d H (x-a) (y-b) u v)
    (step : Γ ⊢[PRAAx] le one (distance B (x-a) (y-b) u v)) :
    Γ ⊢[PRAAx] apart kernelF
      (GaussianNamedProductApartness.height k (anchor B d H (x-a) (y-b) u v)) (kernel B d H x y a b) :=
  original_apart _ _ _ _ _ _ (sigma_name _ _ _ _ _ hB hd) (sigma_name _ _ _ _ _ hB hd)
    ha (punctured B d H (x-a) (y-b) u v hB hd hH hs step)

#print axioms at_difference
#print axioms at_sum
#print axioms classify
#print axioms separated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelFibers
