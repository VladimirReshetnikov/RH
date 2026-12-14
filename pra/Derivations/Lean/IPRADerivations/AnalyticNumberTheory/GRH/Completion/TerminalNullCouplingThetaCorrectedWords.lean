import IPRADerivations.Algebra.FiniteSeries.WordLow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetWords

/-! Compute the corrected prefactor in the original exponent-word indexing. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalJetExponential (scales)
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correctedJet (p k F R S X U C d L W E : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  let T := jetCorrection p k F R S X U C N (wordTable d L q F E) (quo d two)
  jetMul q F R S N (wordTable d L q F W) T
ipra_subst correctedJet [subst_jetMul,subst_jetCorrection,subst_wordLength,subst_wordTable,quo,pw]

def correctedWords (p k F R S X U C d L W E : PTm n) :=
  wordProjection d L (correctedJet p k F R S X U C d L W E)
ipra_subst correctedWords [subst_wordProjection,subst_correctedJet]

theorem corrected_words_at (p k F R S X U C d L W E z r : PTm n)
    (w : Γ ⊢[PRAAx] word d L z r) (hr : Γ ⊢[PRAAx] le r d) :
    Γ ⊢[PRAAx] entry (correctedWords p k F R S X U C d L W E) z ≐
      entry (correctedJet p k F R S X U C d L W E) (LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d L z r) :=
  word_projection_read d L (correctedJet p k F R S X U C d L W E) z r w hr

theorem corrected_words_table (p k F R S X U C d L W E : PTm n) :
    Γ ⊢[PRAAx] wordTable d L (pw p k) F (correctedWords p k F R S X U C d L W E) ≐
      correctedJet p k F R S X U C d L W E := by
  refine word_table_projection _ _ _ _ _ _ ?_
  exact word_prefactor_support p k F R S X U C d L _ _
    (word_table_support _ _ _ _ _) (word_table_support _ _ _ _ _)

/-- A single corrected word table serves all retained coefficients. -/
theorem raw_transfer_prefactor (p k F R S X U D I C d L W A E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (hA : Γ ⊢[PRAAx] wordLow d L (pw p k) F A two)
    (hE : Γ ⊢[PRAAx] wordLow d L (pw p k) F E two) :
    let q := pw p k
    let N := wordLength d L
    let J := wordTable d L q F
    let M := fun t => jetExponential p k F R S X d N t (quo d two)
    let B := jetPerturbation p k F R S X I N (J E)
    let W' := correctedWords p k F R S X U C d L W E
    Γ ⊢[PRAAx] jetMul q F R S N (J W) (M (jetAdd q F N (J A) B)) ≐
      jetMul q F R S N (J W') (M (J A)) := by
  intro q N J M B W'
  refine (word_transfer_prefactor p k F R S X U D I C d L (J W) (J A) (J E)
    hp hs hq hF hR root (word_table_support _ _ _ _ _) (word_table_support _ _ _ _ _)
      (word_table_order _ _ _ _ _ _ hA) (word_table_order _ _ _ _ _ _ hE)).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (corrected_words_table p k F R S X U C d L W E).eqSymm (.eqRefl _)

#print axioms corrected_words_at
#print axioms corrected_words_table
#print axioms raw_transfer_prefactor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
