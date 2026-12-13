import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalCompatibility

/-! Two nodes admit a degree-two section with values zero and one exactly when they are distinct up to sign and periods. In that case the same two-node formula reconstructs every kernel section. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (zeroF oneF zero_fast one_fast multiply_zero_right)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name right_zero)
open TerminalVacuumJacobiSigmaDyadicKernel (same)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name)
open TerminalVacuumJacobiSigmaKernelInterpolate (linearF linear linear_name)
open TerminalVacuumJacobiSigmaKernelScalar (scaleF scale scale_name)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaZeroRatio (carries ratioF)
open TerminalVacuumJacobiSigmaZeroAction (action charts)
open TerminalVacuumJacobiSigmaKernelCoincidence (coincident witnesses)
open TerminalVacuumJacobiSigmaDyadicFibers (equal)
open TerminalVacuumJacobiSigmaZeroSeparation (zero_ne_one excludes_zero)
open TerminalVacuumJacobiSigmaGlobalSolve (solution solve unique)
open TerminalVacuumJacobiSigmaGlobalLagrange (valueF value)
open TerminalVacuumJacobiSigmaGlobalCompatibility (compatible propagate necessary sufficient)
open TerminalVacuumJacobiSigmaGlobalLagrange (reconstruction reproduce)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem separates (g h : PR 2) (P Q B d H : PTm n) (a b x y : ZT n)
    (hP : Γ ⊢[PRAAx] pointCN g P) (hQ : Γ ⊢[PRAAx] pointCN h Q)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] crossEquivalent (linearF g h) zeroF (linear g h P Q B d H a b) zero)
    (hx : Γ ⊢[PRAAx] crossEquivalent (linearF g h) oneF (linear g h P Q B d H x y) one) :
    Γ ⊢[PRAAx] neg (same B a b x y) := by
  have bad (f : PR 2) (R : PTm n) : Γ ⊢[PRAAx] neg (action f B d H R a b x y) := by
    refine .impI ?_
    have c := necessary f g h zeroF oneF R P Q zero one B d H a b x y
      (Γ := action f B d H R a b x y :: Γ) hP.wk hQ.wk hB.wk hd.wk Prf.hyp0 ha.wk hx.wk
    exact (zero_ne_one zero one).impE
      (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (multiply_zero_right f R zero zero)) c)
  refine .impI ?_
  have k := equal B d H a b x y (Γ := same B a b x y :: Γ) hB.wk hd.wk Prf.hyp0
  exact .orE (witnesses B d H a b x y hB.wk hd.wk k)
    ((bad _ _).wk.wk.impE Prf.hyp0) ((bad _ _).wk.wk.impE Prf.hyp0)

theorem criterion (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] Fm.iff (solution zeroF oneF zero one B d H a b x y) (neg (same B a b x y)) := by
  refine .andI (.impI ?_) (.impI (solve _ _ _ _ _ _ _ _ _ _ _ (zero_fast _) (one_fast _)
    hB.wk hd.wk Prf.hyp0))
  exact separates _ _ _ _ B d H a b x y Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    hB.wk hd.wk Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂

def law (B d H : PTm n) (a b x y r s t u : ZT n) :=
  (le one B ⋏ le (num 5) d) ⟶
    Fm.iff (solution zeroF oneF zero one B d H a b x y) (neg (same B a b x y)) ⋏
    (neg (same B a b x y) ⟶ reconstruction B d H a b x y r s t u)

theorem result (B d H : PTm n) (a b x y r s t u : ZT n) :
    Γ ⊢[PRAAx] law B d H a b x y r s t u :=
  .impI (.andI (criterion _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂)
    (.impI (reproduce _ _ _ _ _ _ _ _ _ _ _ Prf.hyp1.andE₁ Prf.hyp1.andE₂ Prf.hyp0)))

theorem interpolation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 19
    (law (var 0) (var 1) (var 2)
      ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ ⟨var 7,var 8⟩ ⟨var 9,var 10⟩
      ⟨var 11,var 12⟩ ⟨var 13,var 14⟩ ⟨var 15,var 16⟩ ⟨var 17,var 18⟩) :=
  closeUniv 19 (result _ _ _ _ _ _ _ _ _ _ _)

#print axioms separates
#print axioms criterion
#print axioms result
#print axioms interpolation_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalSeparation
