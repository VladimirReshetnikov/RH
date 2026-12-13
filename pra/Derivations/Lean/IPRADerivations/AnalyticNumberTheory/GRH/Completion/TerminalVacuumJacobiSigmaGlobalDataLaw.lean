import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalFreeSample

/-! A complete two-sample interpolation criterion for arbitrary signed nodes and Gaussian names. Every fitting section forces admissibility. The converse computes the unique separated solution or a singular family with a freely prescribed additional sample. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalDataLaw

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
open TerminalVacuumJacobiSigmaGlobalFreeSample (fallback realize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def admissible (p q : PR 2) (U V B d H : PTm n) (a b x y : ZT n) :=
  neg (same B a b x y) ⋎ supports p q U V B d H a b x y

def solutions (p q r : PR 2) (U V W B d H : PTm n) (a b x y : ZT n) :=
  (neg (same B a b x y) ⋏ solution p q U V B d H a b x y) ⋎
    (same B a b x y ⋏ fallback p q r U V W B d H a b x y)

theorem required (g h p q : PR 2) (P Q U V B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (he : Γ ⊢[PRAAx] fits g h p q P Q U V B d H a b x y) :
    Γ ⊢[PRAAx] admissible p q U V B d H a b x y := by
  have k := TerminalVacuumJacobiSigmaGlobalKernel.split B d H a b x y hB hd
  have e := TerminalVacuumJacobiSigmaGlobalKernel.classify B d H a b x y hB hd
  exact .orE k (.orI₂ (forced g h p q P Q U V B d H a b x y hB.wk hd.wk Prf.hyp0 he.wk))
    (.orI₁ (e.andE₂.andE₂.andE₁.wk.impE Prf.hyp0))

theorem classify (p q r : PR 2) (U V W B d H : PTm n) (a b x y : ZT n)
    (hU : Γ ⊢[PRAAx] pointCN p U) (hV : Γ ⊢[PRAAx] pointCN q V) (hW : Γ ⊢[PRAAx] pointCN r W)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] Fm.iff (admissible p q U V B d H a b x y) (solutions p q r U V W B d H a b x y) := by
  have k := TerminalVacuumJacobiSigmaGlobalKernel.split B d H a b x y hB hd
  have e := TerminalVacuumJacobiSigmaGlobalKernel.classify B d H a b x y hB hd
  refine .andI (.impI (.orE k.wk ?_ ?_)) (.impI (.orE Prf.hyp0 (.orI₁ Prf.hyp0.andE₁) ?_))
  · refine .orI₂ (.andI Prf.hyp0 (realize p q r U V W B d H a b x y
      hU.wk.wk hW.wk.wk hB.wk.wk hd.wk.wk ?_))
    exact .orE Prf.hyp1 (.botE _ (Prf.hyp0.impE Prf.hyp1)) Prf.hyp0
  · refine .orI₁ (.andI (e.andE₂.andE₂.andE₁.wk.wk.impE Prf.hyp0) ?_)
    exact solve p q U V B d H a b x y hU.wk.wk hV.wk.wk hB.wk.wk hd.wk.wk
      (e.andE₂.andE₂.andE₁.wk.wk.impE Prf.hyp0)
  · refine .orI₂ (.orE Prf.hyp0.andE₂ ?_ ?_)
    · exact forced _ _ p q _ _ U V B d H a b x y hB.wk.wk.wk hd.wk.wk.wk Prf.hyp1.andE₁
        Prf.hyp0.andE₂.andE₁
    · exact forced _ _ p q _ _ U V B d H a b x y hB.wk.wk.wk hd.wk.wk.wk Prf.hyp1.andE₁
        Prf.hyp0.andE₂.andE₁

def law (p q r : PR 2) (U V W B d H : PTm n) (a b x y : ZT n) :=
  (le one B ⋏ le (num 5) d ⋏ pointCN p U ⋏ pointCN q V ⋏ pointCN r W) ⟶
    Fm.iff (admissible p q U V B d H a b x y) (solutions p q r U V W B d H a b x y)

theorem result (p q r : PR 2) (U V W B d H : PTm n) (a b x y : ZT n) :
    Γ ⊢[PRAAx] law p q r U V W B d H a b x y :=
  .impI (classify _ _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁)

theorem solutions_closed (p q r : PR 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 14
    (law p q r (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      ⟨var 6,var 7⟩ ⟨var 8,var 9⟩ ⟨var 10,var 11⟩ ⟨var 12,var 13⟩) :=
  closeUniv 14 (result _ _ _ _ _ _ _ _ _ _ _ _ _)

#print axioms required
#print axioms classify
#print axioms result
#print axioms solutions_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalDataLaw
