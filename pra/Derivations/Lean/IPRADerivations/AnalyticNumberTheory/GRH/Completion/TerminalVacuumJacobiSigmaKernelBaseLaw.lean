import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelBase

/-! The two concrete degree-two sections have no common zero
near any lattice point or its real half-period translate. The same
radius works simultaneously on every positive mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelBaseLaw

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameReciprocal (apart name_fast product_one)
open GaussianNameRingLaws (zeroF)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaHalfMultiplier (mu mu_name)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel square square_name kernel_name)
open TerminalVacuumJacobiSigmaKernelHalfSquare (shift_row shift_square)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriodFactor (undo_name multiplier_unit)
open TerminalVacuumJacobiSigmaZeroSeparation (zero_ne_one)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open TerminalVacuumJacobiSigmaHalfApart (coset translated)
open TerminalVacuumJacobiSigmaKernelBase (base next_square previous_square square_nonzero)
open TerminalVacuumJacobiSigmaLatticeDistance (at_point distance)
open TerminalVacuumJacobiSigmaLatticeIsolation (near punctured)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pair (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (small : Γ ⊢[PRAAx] near B d H a b u v) :
    Γ ⊢[PRAAx] neg (base B d H a b) ⋏ neg (base B d H (a+halfPoint B) b) := by
  refine .orE (lt_or_le zero (distance B a b u v)) ?_ ?_
  · let Δ := lt zero (distance B a b u v) :: Γ
    have apartness := punctured B d H a b u v (Γ := Δ) hB.wk hd.wk hH.wk small.wk Prf.hyp0
    have nz := square_nonzero B d H _ a b hB.wk hd.wk apartness
    exact .andI (.impI (nz.wk.impE Prf.hyp0.andE₁))
      (.impI (nz.wk.impE (previous_square B d H a b hB.wk.wk hd.wk.wk Prf.hyp0)))
  · let Δ := le (distance B a b u v) zero :: Γ
    have lattice := at_point B a b u v (Γ := Δ) (le_antisymm Prf.hyp0 (zero_le _))
    have shifted : Δ ⊢[PRAAx] coset B (a+halfPoint B) b u v :=
      .andI (by ipra_lc [halfPoint] ZT.toZ_eq lattice.andE₁) lattice.andE₂
    have apartness := translated B d H (a+halfPoint B) b u v hB.wk hd.wk shifted
    have nz := square_nonzero B d H _ (a+halfPoint B) b hB.wk hd.wk apartness
    exact .andI (.impI (nz.wk.impE (next_square B d H a b hB.wk.wk hd.wk.wk Prf.hyp0)))
      (.impI (nz.wk.impE Prf.hyp0.andE₁))

def statement (B d H : PTm n) (a b u v : ZT n) :=
  (le one B ⋏ le (num 5) d ⋏ le one H ⋏ near B d H a b u v) ⟶
    neg (base B d H a b) ⋏ neg (base B d H (a+halfPoint B) b)

theorem base_law (B d H : PTm n) (a b u v : ZT n) : Γ ⊢[PRAAx] statement B d H a b u v := by
  refine .impI ?_
  let input := le one B ⋏ le (num 5) d ⋏ le one H ⋏ near B d H a b u v
  have h : input :: Γ ⊢[PRAAx] input := Prf.hyp0
  exact pair B d H a b u v h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂

theorem base_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (statement (var 0) (var 1) (var 2) (decode (var 3)) (decode (var 4)) (decode (var 5)) (decode (var 6))) :=
  closeUniv 7 (base_law _ _ _ _ _ _ _)

#print axioms pair
#print axioms base_law
#print axioms base_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelBaseLaw
