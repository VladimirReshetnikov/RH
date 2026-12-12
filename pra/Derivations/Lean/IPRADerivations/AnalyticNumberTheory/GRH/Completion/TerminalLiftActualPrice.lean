import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRateChoice

/-! Apply the two sides of the signed floor to the actual source
diagram. The upper comparison uses the literal projected-column
debit, and the response tests have exactly the coefficient-mass
allowance of the ordinary endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftActualPrice

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLiftDiagram (payload rates sufficient observed at_source)
open TerminalLiftKernel (Program)
open TerminalLiftKernel.Program (allowance)
open TerminalLiftRateChoice (chosen room selected)
open TerminalLiftScaledRows (input)
open TerminalRateBudget (scale scale_positive)
open TerminalRateCeiling (top bottom paid)
open TerminalRateClearing (denominator)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRestrictedResponse (tests)

variable {Γ : List (Fm PTm 1)}

theorem tests_of_sum (p : Program) (F U m l b N G X y k B c d W D R H u Y : PTm 1) (i a C : ZT 1)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] ap2 (sumF TerminalLiftDiagram.terms) k y ≐ R)
    (h : Γ ⊢[PRAAx] TerminalLiftDiagram.covered k W (scale H u) D R i a (allowance H u Y C))
    (obs : Γ ⊢[PRAAx] observed p F U m l b N G X y k B c d W (scale H u) D i a) :
    Γ ⊢[PRAAx] tests F U m l b N G X (TerminalRestrictedMassPrice.response H u Y C) := by
  let J := scale H u
  have hj := scale_positive H u hh
  have ok := sufficient k W J D y R i a _ hd hr h
  have rows := p.rows_quoted rates F U m l b N G X (top J i) (bottom J i) (input W J D y) k B
    (top J a) (bottom J a) c d W J _ _ _ hj (paid J i hj) (paid J a hj) ok obs
  exact (p.withRates rates).at_mass F U m l b N G X (top J i) (bottom J i) (pairT J (input W J D y))
    k B (top J a) (bottom J a) c d H u Y C hh rows

theorem actual (s : Inputs) (x t B D M L u : PTm 1) (p : Program)
    (A U m l b N G X T c d : PTm 1) (i a : ZT 1) :
    let q := level s x t D
    let z := data s x t B q
    let k := z.lifts
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let F := fact L
    let P := logNum M F q
    let H := denominator s x t B
    let R := diagram s x t B D M L
    let debit := E*(x*z.base)*totalPlaceCount x*P
    let y := payload s x t B D M L
    let C := chosen x k f F P E R debit H
    (Γ ⊢[PRAAx] le one H) → (Γ ⊢[PRAAx] le one (E*F)) →
    (Γ ⊢[PRAAx] room x k f F P E debit H u i a) →
    (Γ ⊢[PRAAx] observed p A U m l b N G X y k T c d x (scale H u) (E*F) i a) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*C)
      (ZT.ofNat H*(ZT.ofNat (R+E*branch x k f F P)-ZT.ofNat debit)) ⋏
      tests A U m l b N G X (TerminalRestrictedMassPrice.response H u
        (succ (succ (pw x (num 60)))) C)) := by
  intro q z k f E F P H R debit y C hh hd margin obs
  have covered := TerminalLiftRateChoice.response x k f F P E R debit H u i a hd margin
  exact .andI (selected x k f F P E R debit H hd)
    (tests_of_sum p A U m l b N G X y k T c d x (E*F) R H u (succ (succ (pw x (num 60)))) i a C
      hh hd (at_source s x t B D M L) covered obs)

#print axioms tests_of_sum
#print axioms actual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftActualPrice
