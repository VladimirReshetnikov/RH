import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstRow

/-! The packed row contraction agrees with a weighted sum over uncollected terms. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_coordinate (w g : PTm 2) (p k K F P x J R l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k K) (hl : Γ ⊢[PRAAx] lt l F)
    (h : Γ ⊢[PRAAx] bounded P R) (hJ : Γ ⊢[PRAAx] lt R J)
    (row : Γ ⊢[PRAAx] reads g (pw p K) F P x J) :
    Γ ⊢[PRAAx] entry (weightedVector w g (pw p k) F J x) l ≐ entry (action w (pw p k) F P x) l := by
  have hq := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm)
  have e := pairing_prefix w P l x (count P) J R (le_refl _) h hJ
  refine Prf.eqTrans ?_ (congrAp2 remF e (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ hq ?_
  ipra_enter [hj] with [hp,hk,hl] using [Fermat.subst_prime,subst_count]
  have a := row.allOpen.wk.impE hj
  simp only [Syn.shift,pw,subst_ap2] at a
  exact row_term w g _ _ _ _ _ _ _ _ hp hk hl a

theorem pair_collected (w g : PTm 2) (p k K F P x J R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k K)
    (h : Γ ⊢[PRAAx] bounded P R) (hJ : Γ ⊢[PRAAx] lt R J)
    (row : Γ ⊢[PRAAx] reads g (pw p K) F P x J) :
    Γ ⊢[PRAAx] weightedVector w g (pw p k) F J x ≐ action w (pw p k) F P x := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hk,h,hJ,row] using [Fermat.subst_prime,subst_action,subst_weightedVector,
    subst_bounded,subst_reads]
  exact row_coordinate w g _ _ _ _ _ _ _ _ _ hp hk hl h hJ row

#print axioms row_coordinate
#print axioms pair_collected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
