import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullConvolution

/-! # Compute the full product at the reduced relation

Keep the packet width unchanged and reduce all digits of the
defining relation. The claim includes products whose ordinary
convolution crosses the full width. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open HeckeColengthMonicPrimeReduction (primeWordAgreement subst_primeWordAgreement)
open HeckeColengthMonicPrimeDivision (monic_prime_division_agreement)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_at
  pack_residue_vector_lt)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthMonicWordMultiplication (reducedWordProduct)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residueRelation (q p F R : PTm n) :=
  packResidueVector p F (residueWordVector q F R)
ipra_subst residueRelation [subst_packResidueVector,residueWordVector,subst_digitRows]

theorem residue_relation_lt (q p F R : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (residueRelation q p F R) (pw p F) :=
  pack_residue_vector_lt _ _ _ hp

theorem residue_relation_agrees (q p F R : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] primeWordAgreement q p F R (residueRelation q p F R) := by
  unfold primeWordAgreement
  ipra_enter [hj] with [hp] using [subst_residueRelation]
  exact (congrAp2 remF (residue_word_vector_at _ _ _ _ hj).eqSymm (.eqRefl _)).eqTrans
    (pack_residue_vector_at _ _ _ _ hp hj).eqSymm

theorem full_product_digit (q p F R A B j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hj : Γ ⊢[PRAAx] lt j F) :
    Γ ⊢[PRAAx] rem (coef q (monicProductCode q F R A B) j) p ≐
      coef p (monicProductCode p F (residueRelation q p F R)
        (scalarVector p F one A) (scalarVector p F one B)) j := by
  have prod := convolution_agreement q p (F+F) _ _ _ _ hq hp hd
    (packed_agreement q p F _ A hq hp hd) (packed_agreement q p F _ B hq hp hd)
  have div := monic_prime_division_agreement q p _ F F R _ _ _ hq hp
    (eq_of_dvd' (Common.pos_of_one_le hp) hd)
    (residue_relation_agrees q p F R hp) prod (pmul_lt _ _ _ _ hp)
  have width : Γ ⊢[PRAAx] monus (F+F) F ≐ F :=
    add_left_cancel (width_eq (le_add_right F F))
  unfold monicProductCode reducedWordProduct rmod
  refine (congrAp2 remF (coef_congr (.eqRefl _)
    (remAt_congr (.eqRefl _) (.eqRefl _) width (.eqRefl _) (.eqRefl _) width) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  exact (agreement_at _ _ _ _ _ _ div (lt_of_lt_of_le hj (le_add_right _ _))).eqTrans
    (coef_congr (.eqRefl _)
      (remAt_congr (.eqRefl _) (.eqRefl _) width.eqSymm (.eqRefl _) (.eqRefl _) width.eqSymm) (.eqRefl _))

#print axioms residue_relation_lt
#print axioms residue_relation_agrees
#print axioms full_product_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
