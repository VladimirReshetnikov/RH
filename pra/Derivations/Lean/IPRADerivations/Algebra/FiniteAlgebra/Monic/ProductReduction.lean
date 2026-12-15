import IPRADerivations.Algebra.FiniteAlgebra.Monic.DivisionReduction
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicWordProjection
import IPRADerivations.Algebra.PolynomialWords.PolyMonomial
import IPRADerivations.Core.InductTactics

/-! # Reduction of a packed product at the full quotient width

Pad both inputs through the convolution width. Agreement of the
resulting words is preserved by every step of monic division. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.PolynomialWords
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_at
  pack_residue_vector_lt)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthMonicWordMultiplication (reducedWordProduct)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packed_agreement (q p F N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q) :
    Γ ⊢[PRAAx] primeWordAgreement q p N (packResidueVector q F A)
      (packResidueVector p F (scalarVector p F one A)) := by
  unfold primeWordAgreement
  ipra_enter [_hj] with [hq,hp,hd] using [subst_packResidueVector,subst_scalarVector,dvd]
  ipra_scope j sh Δ shifting [q,p,F,A]
  ipra_cases (lt_or_le j F') as [lo,hi] with [hq,hp,hd]
  · exact agreement_at _ _ _ _ _ _ (pack_project p' q' F' F' A' hp hq hd (le_refl _)) lo
  · refine (congrAp2 remF (coef_high_zero hq (pack_residue_vector_lt _ _ _ hq) hi)
      (.eqRefl _)).eqTrans ?_
    exact (rem_zero _).eqTrans (coef_high_zero hp (pack_residue_vector_lt _ _ _ hp) hi).eqSymm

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

#print axioms packed_agreement
#print axioms full_product_digit

end LeanProofs.IPRA.Algebra.FiniteAlgebra
