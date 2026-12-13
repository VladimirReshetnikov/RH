import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalSingularData

/-! Solve every compatible singular interpolation problem with arbitrary prescribed auxiliary value at a separated fixed node. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalFreeSample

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
open TerminalVacuumJacobiSigmaGlobalSingularData (fits supports auxiliary forced complete)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def left (p q r : PR 2) (U V W B d H : PTm n) (a b x y : ZT n) :=
  let L := value r p W U B d H o o a b
  let F := valueF r p
  let P := L o o
  let Q := L (halfPoint B) o
  fits F F p q P Q U V B d H a b x y ⋏ crossEquivalent (linearF F F) r (linear F F P Q B d H o o) W

def right (p q r : PR 2) (U V W B d H : PTm n) (a b x y : ZT n) :=
  let L := value p r U W B d H a b (halfPoint B) o
  let F := valueF p r
  let P := L o o
  let Q := L (halfPoint B) o
  fits F F p q P Q U V B d H a b x y ⋏
    crossEquivalent (linearF F F) r (linear F F P Q B d H (halfPoint B) o) W

theorem at_origin (p q r : PR 2) (U V W B d H : PTm n) (a b x y : ZT n)
    (hU : Γ ⊢[PRAAx] pointCN p U) (hW : Γ ⊢[PRAAx] pointCN r W)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hs : Γ ⊢[PRAAx] supports p q U V B d H a b x y)
    (hn : Γ ⊢[PRAAx] neg (same B o o a b)) :
    Γ ⊢[PRAAx] left p q r U V W B d H a b x y := by
  have e := solve r p W U B d H o o a b hW hU hB hd hn
  exact .andI (complete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e.andE₁ e.andE₂.andE₁ hB hd hs
    e.andE₂.andE₂.andE₂) e.andE₂.andE₂.andE₁

theorem at_half (p q r : PR 2) (U V W B d H : PTm n) (a b x y : ZT n)
    (hU : Γ ⊢[PRAAx] pointCN p U) (hW : Γ ⊢[PRAAx] pointCN r W)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hs : Γ ⊢[PRAAx] supports p q U V B d H a b x y)
    (hn : Γ ⊢[PRAAx] neg (same B a b (halfPoint B) o)) :
    Γ ⊢[PRAAx] right p q r U V W B d H a b x y := by
  have e := solve p r U W B d H a b (halfPoint B) o hU hW hB hd hn
  exact .andI (complete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e.andE₁ e.andE₂.andE₁ hB hd hs
    e.andE₂.andE₂.andE₁) e.andE₂.andE₂.andE₂

def fallback (p q r : PR 2) (U V W B d H : PTm n) (a b x y : ZT n) :=
  (neg (same B o o a b) ⋏ left p q r U V W B d H a b x y) ⋎
    (neg (same B a b (halfPoint B) o) ⋏ right p q r U V W B d H a b x y)

theorem realize (p q r : PR 2) (U V W B d H : PTm n) (a b x y : ZT n)
    (hU : Γ ⊢[PRAAx] pointCN p U) (hW : Γ ⊢[PRAAx] pointCN r W)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hs : Γ ⊢[PRAAx] supports p q U V B d H a b x y) :
    Γ ⊢[PRAAx] fallback p q r U V W B d H a b x y := by
  refine .orE (auxiliary B d H a b hB hd) (.orI₁ (.andI Prf.hyp0 ?_)) (.orI₂ (.andI Prf.hyp0 ?_))
  · exact at_origin p q r U V W B d H a b x y hU.wk hW.wk hB.wk hd.wk hs.wk Prf.hyp0
  · exact at_half p q r U V W B d H a b x y hU.wk hW.wk hB.wk hd.wk hs.wk Prf.hyp0

#print axioms at_origin
#print axioms at_half
#print axioms realize

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalFreeSample
