import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripAll
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayResidualPadTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayResidualBound

/-! The padded grade needed for a nonzero determinant word fits the unused part of the integer shift. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume address subst_address
  slotSite slotHeight slotOrdinal slotRow slot_indices subst_slotSite subst_slotHeight subst_slotOrdinal subst_slotRow)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open Primes (prime)
open Fermat (subst_prime)
open Primes (prime)
open GaussianRationalHorner (qzero)
open TerminalJetDivisibility (coefficient)
open MinorSource (records sites targets width degree)
open MinorAxis (setup)
open GradeBudget (histogram enough amount filling)

open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalJetChain (subst_charge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def due (b I d e : PTm n) :=
  let N := slotCount a.Q b
  TerminalJetChain.charge (gradesAt a b I) (degreeCounts (succ d) e N) N

def needed (b D I d e : PTm n) := quo (pw a.p a.J*d + due a b I d e) (pw a.p a.J*D)

theorem grade_allowance (E V G C m b D I e w : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C m a.Q b) a.records a.Q)
    (num : Γ ⊢[PRAAx] enough (histogram a V) a.counts a.Q a.N)
    (hw : Γ ⊢[PRAAx] le (filling a (tariffsAt a b) V) w)
    (live : let T := records a.records E V G C m a.Q b
            let r := width a.records a.Q
            Γ ⊢[PRAAx] neg (coefficient (slotFilling b (sites T a.records a.Q)
              (targets T a.records a.Q) r) r (degree T a.records a.Q) e ≐ qzero)) :
    let T := records a.records E V G C m a.Q b
    let d := degree T a.records a.Q
    Γ ⊢[PRAAx] le (needed a b D I d e)
      (monus (shiftPrice a.p a.J D I d w a.cost) (filling a (tariffsAt a b) V)) := by
  intro T d
  let W := tariffsAt a b
  have layout := MinorSource.coherent_layout T a.records zero a.Q _ G C m b shape
    (MinorSource.addressed_coherent T a.records zero a.Q G C m b
      (MinorSource.records_addressed _ _ _ _ _ _ _ _))
  have eq : Γ ⊢[PRAAx] due a b I d e ≐ amount a b W zero I d e :=
    padded_amount a.Q b (pw a.p a.J * I) (residual a b I) _ _ _ e layout live
  exact le_congr (congrAp2 quoF (congrAdd (.eqRefl _) eq.eqSymm) (.eqRefl _)) (.eqRefl _)
    (residual_allowance a E V G C m b W D I e w hp hd hb shape num hw live)

#print axioms grade_allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
