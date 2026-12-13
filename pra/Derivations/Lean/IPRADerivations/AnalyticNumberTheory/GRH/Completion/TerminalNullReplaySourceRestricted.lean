import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceRecords

/-! A network can have a larger height bound N than the slot
alphabet b of the current records. The source addresses still use b. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem small_block (p F S H m J U M K A B E N r Q s h x R b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h b) (hb : Γ ⊢[PRAAx] le b N) :
    let W := tables p F S H m J U M K A B E N r Q
    Γ ⊢[PRAAx] liftDet p F S H (block p F S H (cell W s h) x b m s R h) h ≐
      liftDet p F S H (block p F S H (entry U s) x b m s R h) h := by
  intro W
  have e := replay_table_at p F S H m J U M K A B E N r s h (le_trans (le_of_lt hh) hb)
  refine (block_congr p F S H m b h x s R _ _
    ((entry_congr (tables_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs) (.eqRefl h)).eqTrans e)).eqTrans ?_
  ipra_cases (lt_or_eq_of_le (zero_le h)) as [pos,empty] with [hp,hF]
  · exact (siteAt U M K A B E r s).replay_product p F S H m J N h hp hF (input x b m s R h) pos
  · exact block_empty p F S H _ _ h hp hF empty

theorem small_column (p F S H m J U M K A B E N r Q x T V b d j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (shape : Γ ⊢[PRAAx] slotLayout Q b T V d) (hb : Γ ⊢[PRAAx] le b N)
    (hj : Γ ⊢[PRAAx] lt j d) :
    let W := tables p F S H m J U M K A B E N r Q
    let w := assignment p F S H W x Q b m
    Γ ⊢[PRAAx] column p F S H w (entry (slotFilling b T V d) j) ≐
      minor p F S H U x b m (entry T j) (entry V j) := by
  intro W w
  have slot := record_at Q b T V d j shape hj
  exact (column_slot p F S H W x Q b m T V d j hj).eqTrans
    ((lift_det_transpose p F S H _ _ _ hp hF
      (transposed_block p F S H W x Q b m (entry T j) (entry V j) hp slot)).eqTrans
        (small_block p F S H m J U M K A B E N r Q (entry T j) (sndT (entry V j)) x
          (fstT (entry V j)) b hp hF slot.andE₁ slot.andE₂.andE₁ hb))

#print axioms small_block
#print axioms small_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
