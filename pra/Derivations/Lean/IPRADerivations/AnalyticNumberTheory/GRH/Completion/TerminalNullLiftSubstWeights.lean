import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstSupport

/-! For a homogeneous expansion, off-degree weights do not affect the contracted vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange totalDegree)
open TerminalFillingKronecker (substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def agrees (w v : PTm 2) (q d U x : PTm n) :=
  Fm.all (degreeWord (Syn.shift d) (Syn.shift U) (var 0) (Syn.shift d) ⟶
    rem (inst2 w (var 0) (Syn.shift x)) (Syn.shift q) ≐
    rem (inst2 v (var 0) (Syn.shift x)) (Syn.shift q))
ipra_subst agrees [subst_degreeWord,subst_inst2,Syn.shift_subst,Syn.subst_shift]

theorem agrees_at (w v : PTm 2) (q d U x e : PTm n) (h : Γ ⊢[PRAAx] agrees w v q d U x)
    (he : Γ ⊢[PRAAx] degreeWord d U e d) :
    Γ ⊢[PRAAx] rem (inst2 w e x) q ≐ rem (inst2 v e x) q := by
  have read := h.allE e
  simp only [Fm.subst_imp,Fm.subst_eq,subst_degreeWord,subst_inst2,rem,subst_ap2,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] at read
  exact read.impE he

theorem weighted_action_coordinate (w v : PTm 2) (q F d U P x l : PTm n)
    {r : PTm n} (hq : Γ ⊢[PRAAx] q ≐ succ r) (hl : Γ ⊢[PRAAx] lt l F)
    (h : Γ ⊢[PRAAx] homogeneous d U P d) (g : Γ ⊢[PRAAx] agrees w v q d U x) :
    Γ ⊢[PRAAx] entry (action w q F P x) l ≐ entry (action v q F P x) l := by
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm)
  refine rem_sum_congr _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq,h,g] using [subst_count,subst_homogeneous,subst_agrees]
  have e := agrees_at w v _ _ _ _ _ g (word_at _ _ _ _ _ h hi)
  refine (congrAp2 remF (lookup_coordinate w _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (rem_mul_congr hq e (.eqRefl _)).eqTrans
    (congrAp2 remF (lookup_coordinate v _ _ _ _).eqSymm (.eqRefl _))

theorem weighted_action (w v : PTm 2) (q F d U P x : PTm n)
    {r : PTm n} (hq : Γ ⊢[PRAAx] q ≐ succ r) (h : Γ ⊢[PRAAx] homogeneous d U P d)
    (g : Γ ⊢[PRAAx] agrees w v q d U x) :
    Γ ⊢[PRAAx] action w q F P x ≐ action v q F P x := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,h,g] using [subst_homogeneous,subst_action,subst_agrees]
  exact weighted_action_coordinate w v _ _ _ _ _ _ _ hq hl h g

#print axioms agrees_at
#print axioms weighted_action_coordinate
#print axioms weighted_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
