import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftCharged
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBoxAllowance

/-! # A lift with a separate allowance per box

Read the enlarged period at every stage and increase the total
by the exact number of boxes times the increment. This keeps the
cyclic source and the final restriction rates unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open CenteredGeometricPrimeModelGuard (totient_positive)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open TerminalLiftDiagram (withPeriod period_cost)
open TerminalRateDiagramRows (boxes)
open TerminalRateDirection (periodAt)
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount full_count_eq)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_conductor totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalDeterminantProduct (columnPrice)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data geometry)
open TerminalLiftSettled (Price)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRateProjectionAllowance (sourceAllowance)

variable {Γ : List (Fm PTm 1)}

def extraPeriod (s : Inputs) (x L : PTm 1) :=
  boxRate (pw x (num 6)) (levelPower (fullCount s.leftModulus x)) (fact L)

def adjusted (s : Inputs) (x t B I M L : PTm 1) : Price :=
  let δ := extraPeriod s x L
  {charged s x t B I M L with
    R := diagram s x t B I M L+boxes s x t*δ
    y := withPeriod s x t B I M L (periodAt s x t I M L+δ)}

theorem adjusted_paid (s : Inputs) (x t B I M L u : PTm 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hM : Γ ⊢[PRAAx] le one M)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw (data s x t B zero).base two))) L) :
    Γ ⊢[PRAAx] (adjusted s x t B I M L).paid u := by
  let p := level s x t I
  ipra_rcases geometry s x t B p sources.andE₁ sources.andE₂ large hB as ⟨hx,_,rank,_⟩
  have guards := (TerminalRateDiagramRows.cofinal s x t B p zero zero
    sources.andE₁ sources.andE₂ six large hB).andE₂.andE₂.andE₂
  have hh := (exact_scale s x t B sources.andE₁ sources.andE₂ large hB).andE₁
  have hc := (fixed_conductor s x t sources.andE₁ sources.andE₂ large).andE₁
  have hd := Common.one_le_mul _ _
    (Common.one_le_mul _ _ Common.one_le_two (totient_positive _ hc)) (factorial_positive L)
  exact (adjusted s x t B I M L).pay u (le_trans (by ipra_le!) hx) rank hh hd
    (period_cost s x t B I M L (extraPeriod s x L) hM guards fit)

private theorem within_allowance (D E F R O debit f g a A T : PTm 1) (C : ZT 1)
    (eq : Γ ⊢[PRAAx] f ≐ g)
    (room : Γ ⊢[PRAAx] le T (num 4*E*f*a*A))
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*C)
      (ZT.ofNat D*(ZT.ofNat (R+T+num 13*E*g*a*A+E*O)-ZT.ofNat debit))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*C)
      (ZT.ofNat D*(ZT.ofNat (R+E*(O+sourceAllowance f a A))-ZT.ofNat debit)) := by
  have cost : Γ ⊢[PRAAx] le (T+num 13*E*g*a*A) (E*sourceAllowance f a A) := by
    ipra_rw [← eq]
    unfold sourceAllowance
    ipra_le sl room + 3*𝔞 (E*f*a*A)
  ipra_zle zsl h + 𝔞 D*sl cost

theorem adjusted_column (s : Inputs) (t B I M L u : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (horizon : Γ ⊢[PRAAx] le (M*succ (data s cutoffCoordinate t B zero).base) L)
    (h : Γ ⊢[PRAAx] (adjusted s cutoffCoordinate t B I M L).paid u) :
    let x := cutoffCoordinate
    Γ ⊢[PRAAx] le (num 32*weight s x L) (pw x (num 6)*extraPeriod s x L) ⋏
      columnPrice s t B I M L (adjusted s x t B I M L).rate := by
  intro x
  let p := level s x t I
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact L
  let P := logNum M F p
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  ipra_rcases geometry s x t B p srcF srcG places hB as ⟨hx,_,_,_,size,_⟩
  have pos := le_trans (Common.one_le_succ (num 3)) hx
  have hr := pw_one_le pos (num 6)
  have step := le_trans (pw_le_pw_exp pos (show Γ ⊢[PRAAx] le (num 6) (num 124) by ipra_le!)) size
  have base : Γ ⊢[PRAAx] le z.base (M*succ z.base) := by ipra_le! with [hM]
  have hf : Γ ⊢[PRAAx] le (pw x (num 6)) F :=
    le_trans (le_trans step (le_trans base horizon)) (le_fact L)
  have logs := (TerminalRateCyclicSourceCap.cofinal s x t B p M L srcF srcG large hB hM horizon).andE₁
  have count := (TerminalRateDiagramRows.cofinal s x t B p zero zero srcF srcG six places hB).andE₁
  have fit := box_allowance (pw x (num 6)) E F (boxes s x t) f (x*z.base) (logNum M F z.base)
    hr hf count logs
  refine .andI (le_congr (mul_assoc _ _ _) (.eqRefl _) fit.andE₁) ?_
  exact within_allowance (denominator s x t B) E F (diagram s x t B I M L)
    (branch x z.lifts f F P) (E*(x*z.base)*totalPlaceCount x*P) f z.placeCount
    (x*z.base) (logNum M F z.base) _ _ (full_count_eq _ _ srcF.andE₁ six) fit.andE₂ h.andE₁

#print axioms adjusted_paid
#print axioms adjusted_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
