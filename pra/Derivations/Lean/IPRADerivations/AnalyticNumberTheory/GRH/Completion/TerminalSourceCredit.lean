import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceGain
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossBudget

/-! A lower estimate for the chosen exponent can be proved using the
unrounded source gain, the full loss at one ninth scale, and an
independent bound on the rounding sum. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceCredit

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open PolynomialBisection (zle_scale_cancel)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderHarmonicBound (logNum)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainPrice (target)
open TerminalGainCeiling (exponent greatest)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (level)
open TerminalOriginalPrimeLossCharge (unitCharge)
open TerminalPrimeLossBudget (source_loss_nine)
open TerminalSourceGain (scale mesh length copiesAt supported enough copied)

variable {Γ : List (Fm PTm 1)}

def count (s : SourceData) := succ s.exceptionPrime
def factor (s : SourceData) := s.baseLogDen*num 9
def lossBound (s : SourceData) (G : PTm 1) :=
  let L := s.baseLogNum
  (two*fact s.far)*s.placeCount*(s.near*s.base)*(L*L*L)*G

def levelBudget (s : SourceData) (M G : PTm 1) :=
  le (level s.far s.lifts s.placeCount s.base s.baseLogDen*logNum M G s.exceptionPrime)
    (unitCharge s.placeCount (s.near*s.base) s.baseLogNum (logNum M G s.far)*fact s.far)

theorem source_cost (s : SourceData) (B q M G : PTm 1)
    (hL : s.baseLogNum = logNumerator B q s.far) (hF : s.baseLogDen = logDenominator B s.far)
    (hm : Γ ⊢[PRAAx] le two s.lifts) (hN : Γ ⊢[PRAAx] le (num 8) s.far)
    (hp : Γ ⊢[PRAAx] le s.far s.exceptionPrime)
    (hB : Γ ⊢[PRAAx] le one B) (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le q s.far)
    (levelPaid : Γ ⊢[PRAAx] levelBudget s M G) :
    Γ ⊢[PRAAx] le (factor s*ap2 (sumF (s.lossCost M G)) (count s) (var 0)) (lossBound s G) := by
  have pay := source_loss_nine (s.lossCost M G) (var 0) s.twist s.far s.exceptionPrime s.lifts s.placeCount
    (s.near*s.base) s.base B q M G hm hN hp hB hq hQ
  dsimp only at pay
  rw [← hL,← hF] at pay
  refine le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (pay levelPaid ?_)
  refine .allI (.impI ?_)
  rw [s.loss_cost_at]
  have η (f : PTm 1) : scalarAt f (Syn.shift (var 0 : PTm 1)) = Syn.shift f := by
    unfold scalarAt Syn.shift
    congr 1
    funext i; fin_cases i; rfl
  have e : Syn.shift (s.near*s.base) = Syn.shift s.near*Syn.shift s.base := by
    simp only [Syn.shift,PTm.subst_mul]
  simp only [η,e]
  exact .eqRefl _

def comparison (s : SourceData) (w : PTm 2) (r D G V : PTm 1) (b : ZT 1) :=
  let gain := ap2 (sumF (s.signed.pos*w)) (count s) (var 0)
  zle (ZT.ofNat (factor s)*(ZT.ofNat (scale s)*b))
    (ZT.ofNat (D*(two*r))*(ZT.ofNat (factor s)*(ZT.ofNat gain-ZT.ofNat V)-ZT.ofNat (lossBound s G)))

theorem cleared (s : SourceData) (w : PTm 2) (r D G U V : PTm 1) (b : ZT 1)
    (hF : Γ ⊢[PRAAx] le one s.baseLogDen)
    (cost : Γ ⊢[PRAAx] le (factor s*U) (lossBound s G))
    (h : Γ ⊢[PRAAx] comparison s w r D G V b) :
    Γ ⊢[PRAAx] enough s w r (count s) D U V b := by
  have pos : Γ ⊢[PRAAx] le one (factor s) := by ipra_pos using [factor]
  unfold comparison at h
  apply zle_scale_cancel pos
  ipra_zle zsl h + 𝔞 (D*(two*r))*sl cost

theorem lower (s : SourceData) (w : PTm 2) (r D S V : PTm 1) (v b : ZT 1)
    (hS : Γ ⊢[PRAAx] le one S) (hF : Γ ⊢[PRAAx] le one s.baseLogDen)
    (hw : Γ ⊢[PRAAx] supported s w (mesh s r (count s) D) (length s r (count s) D) (count s))
    (cost : let G := fact (length s r (count s) D)
      Γ ⊢[PRAAx] le (factor s*ap2 (sumF (s.lossCost (mesh s r (count s) D) G)) (count s) (var 0))
        (lossBound s G))
    (rounding : Γ ⊢[PRAAx] le (ap2 (sumF (s.divisor*w)) (count s) (var 0)) V)
    (gain : Γ ⊢[PRAAx] comparison s w r D (fact (length s r (count s) D)) V
      (target S (length s r (count s) D) one v b)) :
    Γ ⊢[PRAAx] zle v (exponent S D (copiesAt s r) (count s) b) :=
  greatest S D (length s r (count s) D) _ _ _ hS
    (copied s w r _ _ _ _ _ V _ hF hw (le_refl _) rounding (cleared s w r D _ _ V _ hF cost gain))

#print axioms source_cost
#print axioms lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceCredit
