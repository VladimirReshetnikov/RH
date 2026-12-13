import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearDrop

/-! Supply the unused part of the exponent budget once, in the common multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (records sites targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open HeckeColengthResidueSums (scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianRationalHorner (qmul)
open SourceEvaluation (determinantSum fillings extent)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def supplement (p F P f u A : PTm n) :=
  scalarVector (pw p (succ P)) F (pw p (monus u f)) A

theorem supplement_entry (p F S P f u A B l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F)
    (paid : Γ ⊢[PRAAx] le f u) :
    Γ ⊢[PRAAx] rem (pw p f * entry (liftMul p F S P (supplement p F P f u A) B) l) (pw p (succ P)) ≐
      rem (pw p u * entry (liftMul p F S P A B) l) (pw p (succ P)) := by
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ P)
  have e := (entry_congr (lift_comm p F S P (supplement p F P f u A) B hp hF) (.eqRefl l)).eqTrans
    (lift_scale_right_at p F S P B A _ (pw p (monus u f)) l hp hF hl (scalar_vector_coordinates _ _ _ _))
  refine (rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos e)).eqTrans ?_
  have split := (congrAp2 powF (eq_add_of_le paid) (.eqRefl p)).eqTrans (pw_add p f (monus u f))
  ipra_rw [split,lift_comm p F S P B A hp hF] using [subst_entry]
  exact congrAp2 remF (by ipra_ring) (.eqRefl _)

variable (a : FamilyNetwork 1)

def multiplier (P b W V u : PTm 1) :=
  let f := MinorBudget.total MinorBudget.chargeBody a.records W V a.Q
  supplement a.p a.degree P f u (a.commonFactor P b)

def raw (P b T X d z : PTm 1) :=
  liftMul a.p a.degree a.S P (a.commonFactor P b)
    (ReplaySource.rawValue a P T b (inputs a P b X d z))

theorem charged {Δ : List (Fm PTm 1)} (P W b X E V G C u z l : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hb : Δ ⊢[PRAAx] le b a.N)
    (shape : Δ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (hl : Δ ⊢[PRAAx] lt l a.degree)
    (paid : Δ ⊢[PRAAx] le (MinorBudget.total MinorBudget.chargeBody a.records W V a.Q) u) :
    let T := records a.records E V G C a.m a.Q b
    let r := width a.records a.Q
    let S := sites T a.records a.Q
    let Y := targets T a.records a.Q
    let d := traceHeightSum Y r r
    let A := multiplier a P b W V u
    Δ ⊢[PRAAx] entry (twistedSlots a P b S Y r A (network a P W b X) (volume a.Q b a.m) z) l ≐
      rem (pw a.p u * entry (raw a P b T X d z) l) (pw a.p (succ P)) :=
  (twist_coordinate a P W b X E V G C _ z l hp hb shape hl).eqTrans
    (supplement_entry _ _ _ _ _ _ _ _ _ hp (a.positive hp) hl paid)

#print axioms supplement_entry
#print axioms charged

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
