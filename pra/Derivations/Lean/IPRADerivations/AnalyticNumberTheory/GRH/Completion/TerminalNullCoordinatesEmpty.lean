import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesVector

/-! The single empty coordinate word has weight one and contributes
the unit at every positive lifted precision. -/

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

theorem word_vector_empty_at (p F S H T l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (wordVector p F S H T zero) l ≐ entry (coordinateVector F zero) l := by
  have hF := le_trans (Common.one_le_succ _) hl
  let q := pw p (succ H)
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ _))
  have e : Γ ⊢[PRAAx] wordBasis p F S H zero zero ≐ coordinateVector F zero :=
    (product_fold_zero wordBasisBody _ _ _ _ _).eqTrans (lift_unit_monomial p F S H hp hF)
  have bound := lt_of_le_of_lt (Common.eqb_le_one l zero) (show Γ ⊢[PRAAx] lt one q from hq)
  have h := lt_congr (coordinate_vector_at _ zero _ hl).eqSymm (.eqRefl _) bound
  let t := entry (coordinateVector F zero) l
  have reduced := (div_mod_unique_at (Common.pos_of_one_le (le_trans Common.one_le_two hq))
    (show Γ ⊢[PRAAx] t ≐ q*zero+t by ipra_ring) h).andE₂
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans ?_
  unfold weightedCoordinate
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans reduced
  refine (congrAp2 (sumF _) (pw_zero F) (.eqRefl _)).eqTrans ?_
  refine (sum_succ' _ zero _).eqTrans ((congrAdd (sum_zero _ _) (word_vector_term_at _ _ _ _ _ _ _ _)).eqTrans ?_)
  exact (zero_add _).eqTrans ((congrMul (prod_zero wordWeightBody _) (entry_congr e (.eqRefl _))).eqTrans
    (one_mul _))

theorem word_vector_empty (p F S H T : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] wordVector p F S H T zero ≐ bandProduct p F S H T zero := by
  refine Prf.eqTrans ?_ ((product_fold_zero bandEntry _ _ _ _ T).eqTrans
    (lift_unit_monomial p F S H hp hF)).eqSymm
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp] using [Fermat.subst_prime,subst_wordVector,subst_coordinateVector]
  exact word_vector_empty_at _ _ _ _ _ _ hp hl

#print axioms word_vector_empty_at
#print axioms word_vector_empty

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
