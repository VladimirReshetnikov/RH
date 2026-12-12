import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftDiagramPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainRounding

/-! Select the largest integral column rate below the signed
diagram and restriction budget. Its opposite rounding inequality
pays the response comparison. All losses beyond the three main
powers x^30, x^50 and x^60 are displayed in the branch condition. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftRateChoice

open_ipra
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open TerminalGainArchBranchReserve (overhead)
open TerminalGainRounding (floor floor_bounds)
open TerminalLiftDiagram (covered)
open TerminalLiftKernel.Program (allowance)
open TerminalLiftScaledRows (enough reserve extra)
open TerminalRateBudget (scale refinement raw)
open TerminalRateDirectionBalance (branch)
open TerminalRestrictedMassPrice (remainder)

variable {Γ : List (Fm PTm 1)}

def amount (x m f F P E R debit H : PTm 1) :=
  ZT.ofNat H*(ZT.ofNat (R+E*branch x m f F P)-ZT.ofNat debit)

def chosen (x m f F P E R debit H : PTm 1) :=
  floor (amount x m f F P E R debit H) (E*F)

def rounding (m H u : PTm 1) :=
  let J := scale H u
  num 6*J+num 7+m*(two*J+num 3)+refinement u

def room (x m f F P E debit H u : PTm 1) (i a : ZT 1) :=
  zle (ZT.ofNat (E*F)*(i+a+ZT.ofNat (rounding m H u)))
    (ZT.ofNat (scale H u)*(ZT.ofNat (E*(F*pw x (num 70)+f*m*pw (auxiliaryRank x) (num 8)*P))
      -ZT.ofNat debit))

theorem selected (x m f F P E R debit H : PTm 1) (hd : Γ ⊢[PRAAx] le one (E*F)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*chosen x m f F P E R debit H)
      (amount x m f F P E R debit H) :=
  (floor_bounds _ _ hd).andE₁

theorem response (x m f F P E R debit H u : PTm 1) (i a : ZT 1)
    (hd : Γ ⊢[PRAAx] le one (E*F))
    (h : Γ ⊢[PRAAx] room x m f F P E debit H u i a) :
    Γ ⊢[PRAAx] covered m x (scale H u) (E*F) R i a
      (allowance H u (succ (succ (pw x (num 60)))) (chosen x m f F P E R debit H)) := by
  have back := (floor_bounds (amount x m f F P E R debit H) (E*F) hd).andE₂
  change Γ ⊢[PRAAx] zle (amount x m f F P E R debit H)
    (ZT.ofNat (E*F)*(chosen x m f F P E R debit H+ZT.ofNat one)) at back
  unfold room at h
  unfold covered enough
  refine LeanProofs.IPRA.zle_of_comb (zsl h + 𝔞 (refinement u)*zsl back) ?_ (by znn)
  ipra_close [amount,branch,overhead,allowance,remainder,raw,reserve,extra,rounding,scale]

#print axioms selected
#print axioms response

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftRateChoice
