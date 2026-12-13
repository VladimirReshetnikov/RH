import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeTerms
import IPRADerivations.Foundations.RuntimePermutationInvolution

/-! The lifted determinant is invariant under transposition in every
dimension. Inverting the retained permutation ranks reindexes the
actual signed natural sum in each live coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse
  (inverseRank subst_inverseRank rank_transport rank_involution)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthFiniteInvolution
  (boundedInvolution involutionMappedBody involution_mapped_at sum_reindex_involution)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueDeterminant (termsData residue_determinant_at)
open private detData body det_body_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackDeterminant
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the matrix dimension from the existing coordinate sum data. -/
private def rankBody : PTm 2 :=
  inverseRank (sndT (sndT (sndT (fstT (var 1))))) (var 0)

private theorem rank_body_at (p F S H B h l s : PTm n) :
    Γ ⊢[PRAAx] inst2 rankBody s (pairT (detData p F S H B h) l) ≐ inverseRank h s := by
  dsimp only [detData,termsData]
  ipra_eval [rankBody,subst_inverseRank]

private theorem rank_involutive (p F S H B h l : PTm n) :
    Γ ⊢[PRAAx] boundedInvolution rankBody (count h) (pairT (detData p F S H B h) l) := by
  ipra_enter [hs] using [subst_count,subst_detData]
  ipra_scope s sh Δ shifting [p,F,S,H,B,h,l]
  have r := rank_body_at (Γ := Δ) p' F' S' H' B' h' l' s
  refine .andI (lt_congr r.eqSymm (.eqRefl _) (rank_transport h' s hs).andE₁) ?_
  refine (congrInst2 rankBody r (.eqRefl _)).eqTrans ?_
  exact (rank_body_at _ _ _ _ _ _ _ _).eqTrans (rank_involution h' s hs)

private theorem transpose_sum (p F S H A B h l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (t : Γ ⊢[PRAAx] transposed A B h) :
    Γ ⊢[PRAAx] ap2 (sumF body) (count h) (pairT (detData p F S H A h) l) ≐
      ap2 (sumF body) (count h) (pairT (detData p F S H B h) l) := by
  refine .eqTrans ?_ (sum_reindex_involution body rankBody _ _ (rank_involutive p F S H B h l))
  apply sum_congr_bounded body (involutionMappedBody body rankBody)
  ipra_enter [hs] with [hp,hF,t] using [Fermat.subst_prime,subst_transposed,subst_count,subst_detData]
  ipra_scope s sh Δ shifting [p,F,S,H,A,B,h,l]
  rw [involution_mapped_at]
  refine (det_body_at p' F' S' H' A' h' s l').eqTrans ?_
  have r := rank_body_at (Γ := Δ) p' F' S' H' B' h' l' s
  refine .eqTrans ?_ (congrInst2 body r (.eqRefl _)).eqSymm
  refine .eqTrans ?_ (det_body_at p' F' S' H' B' h' (inverseRank h' s) l').eqSymm
  exact congrMul (sign_term_inverse _ h' s hs)
    (entry_congr (lift_term_transpose p' F' S' H' A' B' h' s hp hF t hs) (.eqRefl l'))

theorem lift_det_transpose_at (p F S H A B h l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (t : Γ ⊢[PRAAx] transposed A B h) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (liftDet p F S H A h) l ≐ entry (liftDet p F S H B h) l := by
  let P := liftPacket p F S H
  let T := productTable P (liftTensor p F H)
  have live := lt_congr (.eqRefl _) (lift_fields p F S H).andE₂.eqSymm hl
  have read (C : PTm n) := residue_determinant_at (modulus P) T (width P) (unit P) C h l live
  exact (read A).eqTrans ((congrAp2 remF (transpose_sum p F S H A B h l hp hF t)
    (.eqRefl (modulus P))).eqTrans (read B).eqSymm)

theorem lift_det_transpose (p F S H A B h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (t : Γ ⊢[PRAAx] transposed A B h) :
    Γ ⊢[PRAAx] liftDet p F S H A h ≐ liftDet p F S H B h := by
  have dim := (lift_fields (Γ := Γ) p F S H).andE₂
  refine packed_vectors_eq_of_entries (width (liftPacket p F S H)) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hF,t,dim] using [Fermat.subst_prime,subst_transposed,
    subst_liftPacket,width,subst_liftDet]
  exact lift_det_transpose_at _ _ _ _ _ _ _ _ hp hF t (lt_congr (.eqRefl _) dim hl)

#print axioms lift_det_transpose_at
#print axioms lift_det_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
