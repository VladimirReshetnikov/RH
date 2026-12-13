import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceRestricted

/-! Use the exact per-column comparison in a single product fold,
including when the source and replay bounds differ. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open MinorSource (records sites targets width)
open MinorAxis (setup)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restricted_factors (p F S H C m J U M K A B E N r Q x T V b d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (shape : Γ ⊢[PRAAx] slotLayout Q b T V d) (hb : Γ ⊢[PRAAx] le b N) :
    let W := tables p F S H m J U M K A B E N r Q
    let w := assignment p F S H W x Q b m
    let v := charged (pw p (succ H)) F C b Q w
    Γ ⊢[PRAAx] factorScales rawBody fillingBody costBody p F H
      (rawData p F S H U x b m T V) (fillingData p F S H v (slotFilling b T V d)) (pairT C (pairT T V)) d := by
  dsimp only
  unfold factorScales
  ipra_enter [hj] with [hp,hF,shape,hb] using [Fermat.subst_prime,subst_slotLayout,subst_fillingData,
    subst_assignment,subst_tables,subst_slotFilling,subst_rawData,subst_charged,subst_inst2,subst_scaledCoordinates]
  ipra_scope j sh Δ shifting [p,F,S,H,C,m,J,U,M,K,A,B,E,N,r,Q,x,T,V,b,d]
  let W := tables p' F' S' H' m' J' U' M' K' A' B' E' N' r' Q'
  let w := assignment p' F' S' H' W x' Q' b' m'
  let v := charged (pw p' (succ H')) F' C' b' Q' w
  have e := small_column p' F' S' H' m' J' U' M' K' A' B' E' N' r' Q' x' T' V' b' d' j hp hF shape hb hj
  exact scale_rewrite _ _ _ _ _ _ _ _ (cost_body_at C' T' V' j)
    ((raw_body_at p' F' S' H' U' x' b' m' T' V' j).eqTrans e.eqSymm)
    (filling_body_at p' F' S' H' v (slotFilling b' T' V' d') j)
    (charged_column p' F' S' H' C' b' Q' w T' V' d' j hp hF shape hj)

theorem restricted_filling (p F S H C m J U M K A B E N r Q x T V b d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (shape : Γ ⊢[PRAAx] slotLayout Q b T V d) (hb : Γ ⊢[PRAAx] le b N) :
    let W := tables p F S H m J U M K A B E N r Q
    let w := assignment p F S H W x Q b m
    let v := charged (pw p (succ H)) F C b Q w
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F (price C T V d)
      (rawProduct p F S H U x b m T V d) (filling p F S H v (slotFilling b T V d) d) :=
  scale_fold rawBody fillingBody costBody p F S H _ _ _ d hp hF
    (restricted_factors p F S H C m J U M K A B E N r Q x T V b d hp hF shape hb)

#print axioms restricted_factors
#print axioms restricted_filling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
