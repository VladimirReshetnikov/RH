import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalSeparation

/-! For singular samples either projective chart can certify the required compatibility. At least one fixed node always supplies an independent auxiliary sample. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalSingularData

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
open TerminalVacuumJacobiSigmaGlobalCompatibility (compatible necessary sufficient)
open TerminalVacuumJacobiSigmaPeakSection (cover)
local notation "RF" => ratioF kernelF
local notation "firstRatio" => TerminalVacuumJacobiSigmaZeroAction.first
local notation "secondRatio" => TerminalVacuumJacobiSigmaZeroAction.second
local notation "o" => ZT.ofNat zero

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fits (g h p q : PR 2) (P Q U V B d H : PTm n) (a b x y : ZT n) :=
  pointCN g P ⋏ pointCN h Q ⋏
    crossEquivalent (linearF g h) p (linear g h P Q B d H a b) U ⋏
    crossEquivalent (linearF g h) q (linear g h P Q B d H x y) V

def supports (p q : PR 2) (U V B d H : PTm n) (a b x y : ZT n) :=
  let test := fun R => action RF B d H R a b x y ⋏ compatible RF p q R U V
  test (firstRatio B d H a b x y) ⋎ test (secondRatio B d H a b x y)

theorem forced (g h p q : PR 2) (P Q U V B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hs : Γ ⊢[PRAAx] same B a b x y)
    (he : Γ ⊢[PRAAx] fits g h p q P Q U V B d H a b x y) :
    Γ ⊢[PRAAx] supports p q U V B d H a b x y := by
  have hs' := witnesses B d H a b x y hB hd (equal B d H a b x y hB hd hs)
  have test (R : PTm n) : Γ ⊢[PRAAx] action RF B d H R a b x y ⟶ compatible RF p q R U V :=
    .impI (necessary RF g h p q R P Q U V B d H a b x y he.andE₁.wk he.andE₂.andE₁.wk hB.wk hd.wk
      Prf.hyp0 he.andE₂.andE₂.andE₁.wk he.andE₂.andE₂.andE₂.wk)
  exact .orE hs' (.orI₁ (.andI Prf.hyp0 ((test _).wk.impE Prf.hyp0)))
    (.orI₂ (.andI Prf.hyp0 ((test _).wk.impE Prf.hyp0)))

theorem complete (g h p q : PR 2) (P Q U V B d H : PTm n) (a b x y : ZT n)
    (hP : Γ ⊢[PRAAx] pointCN g P) (hQ : Γ ⊢[PRAAx] pointCN h Q)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hs : Γ ⊢[PRAAx] supports p q U V B d H a b x y)
    (ha : Γ ⊢[PRAAx] crossEquivalent (linearF g h) p (linear g h P Q B d H a b) U) :
    Γ ⊢[PRAAx] fits g h p q P Q U V B d H a b x y := by
  refine .andI hP (.andI hQ (.andI ha (.orE hs ?_ ?_)))
  · exact sufficient RF g h p q _ P Q U V B d H a b x y
      hP.wk hQ.wk hB.wk hd.wk Prf.hyp0.andE₁ ha.wk Prf.hyp0.andE₂
  · exact sufficient RF g h p q _ P Q U V B d H a b x y
      hP.wk hQ.wk hB.wk hd.wk Prf.hyp0.andE₁ ha.wk Prf.hyp0.andE₂

theorem auxiliary (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] neg (same B o o a b) ⋎ neg (same B a b (halfPoint B) o) := by
  refine .orE (cover B d H a b hB hd) (.orI₁ (.impI ?_)) (.orI₂ (.impI ?_))
  · have e := right_zero B d H a b hB hd
    exact (excludes_zero _ _ _ zero (square_name B d H a b hB.wk.wk hd.wk.wk) Prf.hyp1).impE
      (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ e.wk.wk)
        (equal B d H o o a b hB.wk.wk hd.wk.wk Prf.hyp0))
  · exact (excludes_zero _ _ _ zero (kernel_name B d H (halfPoint B) o a b hB.wk.wk hd.wk.wk)
      Prf.hyp1).impE (equal B d H a b (halfPoint B) o hB.wk.wk hd.wk.wk Prf.hyp0)

#print axioms forced
#print axioms complete
#print axioms auxiliary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalSingularData
