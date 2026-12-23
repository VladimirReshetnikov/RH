import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalRamified
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalStageCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalStagePrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullZeroCofinal

/-! # Classifying the computed prime stages

At the principal floor take the same power cutoff and the same ranks
on both branches. The marks are arbitrary, so the inert construction
can choose them using the actual prime and the selected rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open ModularArithmetic.OppositeResidueLists (minusList)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadBesselScale (halfGap)
open TerminalNullChoice (cofinal_zero_guards)
open TerminalNullChoice.Stage (rankIncrement)
open TerminalOriginalPrimeLoss (smallNonsplit)

variable {Γ : List (Fm PTm 1)}

theorem cofinal_stage_cases (s : Inputs) (x t B P j p marks : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (step : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (hj : Γ ⊢[PRAAx] lt j (data s x t B P).lifts)
    (active : Γ ⊢[PRAAx] smallNonsplit s.twist p (data s x t B P).far ≐ one)
    (cut : StageCutoff Γ (data s x t B P) p (rankIncrement x) j (halfGap x) :=
      .standard (data s x t B P) p (rankIncrement x) j (halfGap x)) :
    let z := data s x t B P
    let h := rankIncrement x
    let g := halfGap x
    let T := cut.last
    let a := z.primeStage p .inert h j g marks T
    let b := z.primeStage p .ramified h j g marks T
    Γ ⊢[PRAAx] ready z (totalPlaceCount x) ⋏ minusList z.modulus z.places ⋏
      z.stagePriceBounds h j g ⋏ (a.valid ⋎ (b.valid ⋏ b.earlyCovered z.lifts zero ⋏
        le (p*z.lifts) x ⋏ le (p*z.lifts*succ z.rank) z.far)) := by
  intro z h g T a b
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have four := dvd_trans_all (dvd_of_multiple (d := two*two) (k := num 4620)
    (x := num 18480) (by ipra_ring)) orig
  have six := dvd_trans_all (dvd_of_multiple (d := num 6) (k := num 3080)
    (x := num 18480) (by ipra_ring)) orig
  ipra_rcases cofinal_zero_guards s x t places srcF.andE₁ four as ⟨three,_,_,minus⟩
  have rd := cofinal_ready s x t B P srcF srcG places hB three four six
  ipra_rcases cofinal_stage_price s x t B P j srcF srcG places hB six hj as ⟨rank,inc,room,pay⟩
  have hp := (z.active_prime_guards rd orig step active).andE₁
  have far := cut.bound rd hp rank inc room
  have alternatives := z.ordinary_stage_cases h j g marks T rd orig step res active rank inc room far
  have ram : Γ ⊢[PRAAx] (p ≐ s.twist) ⟶
      le (p*z.lifts) x ⋏ le (p*z.lifts*succ z.rank) z.far := by
    ipra_enter [same] with [srcF,srcG,large,hB]
    exact ramified_layers s x t B P p srcF srcG large hB same
  refine .andI rd (.andI minus (.andI pay ?_))
  ipra_cases alternatives as [good,other] with [ram]
  · exact .orI₁ good
  have ok := other.andE₁
  refine .orI₂ (.andI ok (.andI other.andE₂ (ram.impE ?_)))
  unfold TerminalNullFrame.PrimeStage.valid at ok
  ipra_rcases ok as ⟨_,_,_,_,_,_,_,_,_,_,_,side⟩
  exact side.andE₁

#print axioms cofinal_stage_cases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource
