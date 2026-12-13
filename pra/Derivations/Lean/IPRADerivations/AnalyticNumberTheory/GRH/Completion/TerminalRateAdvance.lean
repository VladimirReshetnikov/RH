import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPriceBound

/-! Choose all observation rates at a bound on the auxiliary count. Only the multiplicities use the eventual rank. The cost of rounding fits inside the same single numerator unit. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateBudget

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLiftKernel.Program (spend)
open TerminalLocalHeight (Budget)
open TerminalRateCeiling (paid under)
open TerminalRateMargin (raised)
open TerminalRateProduct (total aggregate change_scale)

variable {Γ : List (Fm PTm 1)}

theorem prepay (b : Budget) (K u : PTm 1) (h : Γ ⊢[PRAAx] le u K) :
    Γ ⊢[PRAAx] zle
      (total u (charge K b.covolume) (charge K b.short) (charge K b.gammaArch) (charge K b.volumeArch))
      (raw K ((padded b).arch u)) := by
  unfold total charge target raised raw padded Budget.arch refinement
  ipra_zle 𝔞 (num 6)*sl h

theorem advance (b : Budget) (D K k r : PTm 1) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (monus k r) K) :
    let z := rates b D K
    Γ ⊢[PRAAx] under (z.numerator k r) (z.denominator k r) D ((padded b).arch (monus k r)) := by
  intro z
  have hs := scale_positive D K hd
  have upper (a : ZT 1) := paid (scale D K) (target K a) hs
  have issued := aggregate z k r (scale D K)
    (charge K b.covolume) (charge K b.short) (charge K b.gammaArch) (charge K b.volumeArch)
    hs (upper _) (upper _) (upper _) (upper _)
  refine change_scale hs hd (spend hs issued (prepay b K _ h)) ?_
  apply ZT.derive
  simp only [raw,scale,ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

theorem at_columns (b : Budget) (D k r : PTm 1) (hd : Γ ⊢[PRAAx] le one D) :
    let z := rates b D k
    Γ ⊢[PRAAx] under (z.numerator k r) (z.denominator k r) D ((padded b).arch (monus k r)) :=
  advance b D k k r hd (Common.monus_le_self _ _)

#print axioms prepay
#print axioms advance
#print axioms at_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateBudget
