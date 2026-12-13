import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayGradeSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetPair

/-! Encode two active directions and the tested lift coordinate in one admissible index. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def routeWord (s r h k g j l : PTm n) :=
  pairT (pairT (pairT s h) (pairT k r)) (pairT (pairT g j) l)
ipra_subst routeWord

theorem route_data (s r h k g j l : PTm n) :
    let w := routeWord s r h k g j l
    Γ ⊢[PRAAx] (dirSite w ≐ s) ⋏ (dirRow w ≐ r) ⋏ (dirHeight w ≐ h) ⋏ (dirIndex w ≐ k) ⋏
      (partnerHeight w ≐ g) ⋏ (partnerIndex w ≐ j) ⋏ (dirCoordinate w ≐ l) := by
  intro w
  have x := fst_pair (Γ := Γ) (pairT (pairT s h) (pairT k r)) (pairT (pairT g j) l)
  have y := snd_pair (Γ := Γ) (pairT (pairT s h) (pairT k r)) (pairT (pairT g j) l)
  exact .andI x.fstE.fstE (.andI x.sndE.sndE (.andI x.fstE.sndE
    (.andI x.sndE.fstE (.andI y.fstE.fstE (.andI y.fstE.sndE y.sndE)))))

theorem route_admissible (Q N F b s r h k g j l : PTm n)
    (hb : Γ ⊢[PRAAx] le b N) (hs : Γ ⊢[PRAAx] lt s Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hh : Γ ⊢[PRAAx] lt (succ h) b) (hk : Γ ⊢[PRAAx] lt k (succ h))
    (hg : Γ ⊢[PRAAx] lt (succ g) b) (hj : Γ ⊢[PRAAx] lt j (succ g)) (hl : Γ ⊢[PRAAx] lt l F) :
    let w := routeWord s r h k g j l
    Γ ⊢[PRAAx] indicesAdmissible Q N F w ⋏ GradeBudget.fits b w := by
  intro w
  have u := route_data (Γ := Γ) s r h k g j l
  have v := u.andE₂.andE₂
  have z := v.andE₂.andE₂
  have x := congrSucc v.andE₁.eqSymm
  have y := congrSucc z.andE₁.eqSymm
  exact .andI (.andI (lt_congr u.andE₁.eqSymm (.eqRefl _) hs)
    (.andI (lt_congr v.andE₁.eqSymm (.eqRefl _) (le_trans (le_of_lt hh) hb))
      (.andI (lt_congr v.andE₂.andE₁.eqSymm x hk)
        (.andI (lt_congr z.andE₁.eqSymm (.eqRefl _) (le_trans (le_of_lt hg) hb))
          (.andI (lt_congr z.andE₂.andE₁.eqSymm y hj)
            (lt_congr z.andE₂.andE₂.eqSymm (.eqRefl _) hl))))))
    (.andI (lt_congr x (.eqRefl _) hh) (.andI (lt_congr y (.eqRefl _) hg)
      (lt_congr u.andE₂.andE₁.eqSymm (.eqRefl _) hr)))

#print axioms route_data
#print axioms route_admissible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
