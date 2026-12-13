import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceCost

/-! The full lifted filling carries exactly the product of natural
row charges. Replay can be removed from the underlying source product. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def costBody : PTm 2 :=
  cost (fstT (var 1)) (entry (fstT (sndT (var 1))) (var 0)) (entry (sndT (sndT (var 1))) (var 0))

def price (C T V d : PTm n) := ap2 (prodF costBody) d (pairT C (pairT T V))
ipra_subst price

theorem cost_body_at (C T V j : PTm n) :
    Γ ⊢[PRAAx] inst2 costBody j (pairT C (pairT T V)) ≐ cost C (entry T j) (entry V j) := by
  ipra_eval [costBody,subst_cost,subst_entry]

theorem charged_factors (p F S H C N Q w T V d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (shape : Γ ⊢[PRAAx] slotLayout Q N T V d) :
    let v := charged (pw p (succ H)) F C N Q w
    let t := slotFilling N T V d
    Γ ⊢[PRAAx] factorScales fillingBody fillingBody costBody p F H
      (fillingData p F S H w t) (fillingData p F S H v t) (pairT C (pairT T V)) d := by
  dsimp only
  unfold factorScales
  ipra_enter [hj] with [hp,hF,shape] using [subst_scaledCoordinates,subst_inst2,subst_slotLayout,
    subst_fillingData,subst_charged,subst_slotFilling,Fermat.subst_prime]
  ipra_scope j sh Δ shifting [p,F,S,H,C,N,Q,w,T,V,d]
  let v := charged (pw p' (succ H')) F' C' N' Q' w'
  let t := slotFilling N' T' V' d'
  exact scale_rewrite _ _ _ _ _ _ _ _ (cost_body_at C' T' V' j)
    (filling_body_at p' F' S' H' w' t j) (filling_body_at p' F' S' H' v t j)
    (charged_column p' F' S' H' C' N' Q' w' T' V' d' j hp hF shape hj)

theorem charged_filling (p F S H C N Q w T V d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (shape : Γ ⊢[PRAAx] slotLayout Q N T V d) :
    let v := charged (pw p (succ H)) F C N Q w
    let t := slotFilling N T V d
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F (price C T V d)
      (filling p F S H w t d) (filling p F S H v t d) :=
  scale_fold fillingBody fillingBody costBody p F S H _ _ _ d hp hF
    (charged_factors p F S H C N Q w T V d hp hF shape)

theorem charged_filling_replay (p F S H C m J U M K A B E N r Q x T V d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (shape : Γ ⊢[PRAAx] slotLayout Q N T V d) :
    let W := tables p F S H m J U M K A B E N r Q
    let w := assignment p F S H W x Q N m
    let v := charged (pw p (succ H)) F C N Q w
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F (price C T V d)
      (rawProduct p F S H U x N m T V d) (filling p F S H v (slotFilling N T V d) d) := by
  intro W w v
  have e := filling_replay p F S H m J U M K A B E N r Q x T V d hp hF shape
  exact scale_rewrite _ _ _ _ _ _ _ _ (.eqRefl _) e.eqSymm (.eqRefl _)
    (charged_filling p F S H C N Q w T V d hp hF shape)

#print axioms cost_body_at
#print axioms charged_factors
#print axioms charged_filling
#print axioms charged_filling_replay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
