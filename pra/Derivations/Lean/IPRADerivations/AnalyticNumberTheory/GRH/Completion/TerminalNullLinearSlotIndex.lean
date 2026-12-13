import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsGrid

/-! Decode a slot in the padded direction space. Its source variables
occupy the same row of the same site, even for unused directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slotSite (N i : PTm n) := quo (quo (quo i N) N) N
ipra_subst slotSite [quo,subst_ap2]

def slotHeight (N i : PTm n) := rem (quo (quo i N) N) N
ipra_subst slotHeight [quo,rem,subst_ap2]

def slotOrdinal (N i : PTm n) := rem (quo i N) N
ipra_subst slotOrdinal [quo,rem,subst_ap2]

def slotRow (N i : PTm n) := rem i N
ipra_subst slotRow [rem,subst_ap2]

def linearIndex (N m i a : PTm n) := address N m (slotSite N i) (slotRow N i) a
ipra_subst linearIndex

theorem slot_indices (N s h k b : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hk : Γ ⊢[PRAAx] lt k h) (hb : Γ ⊢[PRAAx] lt b N) :
    let i := columnSlot N s h k b
    Γ ⊢[PRAAx] (slotSite N i ≐ s) ⋏ (slotHeight N i ≐ h) ⋏
      (slotOrdinal N i ≐ k) ⋏ (slotRow N i ≐ b) := by
  intro i
  have eq := slot_key_at N s h k b hh hk hb
  exact .andI ((fst_pair _ _).eqSymm.eqTrans eq.fstE)
    (.andI ((fst_pair _ _).eqSymm.eqTrans ((snd_pair _ _).eqSymm.eqTrans eq.sndE).fstE)
      (by
        have e := (snd_pair _ _).eqSymm.eqTrans ((snd_pair _ _).eqSymm.eqTrans eq.sndE).sndE
        exact .andI ((fst_pair _ _).eqSymm.eqTrans e.fstE) ((snd_pair _ _).eqSymm.eqTrans e.sndE)))

theorem linear_bounds (Q N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) :
    Γ ⊢[PRAAx] lt (slotSite N i) Q ⋏ lt (slotRow N i) N := by
  unfold slotCount at hi
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hi))
  have a := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  have b := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) a)
  exact .andI (Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) b))
    (div_mod_at (x := i) pos).andE₂

theorem linear_index_lt (Q N m i a : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] lt (linearIndex N m i a) (volume Q N m) := by
  have bound := linear_bounds _ _ _ hi
  exact address_lt _ _ _ _ _ _ bound.andE₁ bound.andE₂ ha

#print axioms slot_indices
#print axioms linear_bounds
#print axioms linear_index_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
