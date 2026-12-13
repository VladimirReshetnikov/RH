import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentVectors

/-! A product over sites is the literal weight of a coordinate word
in the projected sum. The bound is tested digitwise. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open MinorLift (left subst_left)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open GaussianRationalTupleExpansion (rowProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def within (b e Q U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶ le (digit (Syn.shift b) (Syn.shift e) (var 0)) (Syn.shift U))
ipra_subst within [Syn.subst_shift,Syn.shift_subst,subst_digit]

theorem radix_within (b e Q U : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hU : Γ ⊢[PRAAx] le b (succ U)) :
    Γ ⊢[PRAAx] within b e Q U := by
  unfold within
  ipra_enter [_hs] with [hb,hU]
  exact Common.le_of_lt_succ (lt_of_lt_of_le (tuple_digit_bound _ _ _ hb) hU)

theorem recover_word (p J c F Q w U b e : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le F (succ U))
    (h : Γ ⊢[PRAAx] within b e Q U) :
    Γ ⊢[PRAAx] rowProduct coupled (succ U) Q (pairT (left p J c F w U) (pairT b e)) ≐
      visibleNat (wordWeight F (vectors p F J c (degreeCounts b e Q) Q) Q w) := by
  refine Prf.eqTrans ?_ (visible_product wordWeightBody _ _).eqSymm
  refine GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] with [hp,hF,hU] using [subst_pairT,subst_left,subst_vectors,subst_degreeCounts]
  rw [← GaussianRationalFubini.row_sum_body_at]
  refine (row_digit _ _ _ _ _ _ _ _ _ hp hF hU (h.allOpen.wk.impE hs)).eqTrans ?_
  simp only [inst2,subst_visibleNat]
  exact visible_congr (word_at _ _ _ _ _ _ _ _ _ hs hF).eqSymm

#print axioms radix_within
#print axioms recover_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
