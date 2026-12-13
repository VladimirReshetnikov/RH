import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesBlocks

/-! Join the blocks of equal prefix length and recover the full
vector product at the next site. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (equalResidues subst_equalResidues rem_sum_factor)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_vector_next_at (p F S H T Q l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (wordVector p F S H T (succ Q)) l ≐
      entry (liftMul p F S H (wordVector p F S H T Q) (entry T Q)) l := by
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (step_coordinate_sum _ _ _ _ _ _ _ hp hF hl).eqSymm)
  unfold weightedCoordinate
  refine (congrAp2 remF (congrAp2 (sumF wordCoordinate) (pw_succ _ _) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine rem_block_sum _ _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) ?_
  ipra_enter [hv] with [hp,hF,hl] using [Fermat.subst_prime,subst_wordVectorData,subst_stepData,
    subst_pairT,subst_wordVector,subst_entry]
  exact word_block_sum _ _ _ _ _ _ _ _ hp hF hl hv

private theorem vector_width_eq (F D A B : PTm n)
    (hA : ∃ (f : PTm 2) (x : PTm n), A = Foundations.MasterCertificate.sequence f F x)
    (hB : ∃ (g : PTm 2) (y : PTm n), B = Foundations.MasterCertificate.sequence g D y)
    (e : Γ ⊢[PRAAx] D ≐ F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] A ≐ B := by
  obtain ⟨g,y,rfl⟩ := hB
  have d : Γ ⊢[PRAAx] Foundations.MasterCertificate.sequence g D y ≐
      Foundations.MasterCertificate.sequence g F y := by
    ipra_rw [e] using [Foundations.MasterCertificate.subst_sequence]
  refine Prf.eqTrans (packed_vectors_eq_of_entries F _ _ hA ⟨g,y,rfl⟩ ?_) d.eqSymm
  ipra_enter [hl] with [d] using [Foundations.MasterCertificate.subst_sequence]
  have read := h.allOpen.wk.impE hl
  simp only [Syn.shift,Foundations.MasterCertificate.subst_sequence] at read
  exact read.eqTrans (entry_congr d (.eqRefl _))

theorem word_vector_next (p F S H T Q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] wordVector p F S H T (succ Q) ≐
      liftMul p F S H (wordVector p F S H T Q) (entry T Q) := by
  have widthEq := (lift_fields (Γ := Γ) p F S H).andE₂
  refine vector_width_eq F _ _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ widthEq ?_
  ipra_enter [hl] with [hp,hF] using [Fermat.subst_prime,subst_wordVector,subst_liftMul,subst_entry]
  exact word_vector_next_at _ _ _ _ _ _ _ hp hF hl

#print axioms word_vector_next_at
#print axioms word_vector_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
