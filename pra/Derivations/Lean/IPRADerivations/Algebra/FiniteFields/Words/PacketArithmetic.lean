import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicWordProjection
import IPRADerivations.Algebra.FiniteAlgebra.Monic.PacketEquality
import IPRADerivations.Algebra.FiniteFields.Words.Additive

/-! # Addition and multiplication of packed residue vectors

The finite field and the monic algebra multiply at different working
widths. The unreduced product already fits in the shorter width. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicWordMultiplication (monic_remainder_widen)
open private pmul_widen from IPRADerivations.Algebra.PolynomialWords.ReducedProduct
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector
  pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthResidueAdd (sumVector sum_vector_at)
open TerminalJetResidueProducts (addedCoordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem add_digit (p D X Y Z l : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hl : Γ ⊢[PRAAx] lt l D)
    (hz : Γ ⊢[PRAAx] entry Z l ≐ rem (entry X l + entry Y l) p) :
    Γ ⊢[PRAAx] coef p (packResidueVector p D Z) l ≐
      coef p (WordField.plus p D (packResidueVector p D X) (packResidueVector p D Y)) l := by
  let x := packResidueVector p D X
  let y := packResidueVector p D Y
  have pos := Common.pos_of_one_le hp
  have read := (padd_coef p (WordField.width D) x y hp
    (lt_of_lt_of_le hl (WordField.fits D))).eqTrans
    (congrAp2 remF (congrAdd (pack_residue_vector_at p D X l hp hl)
      (pack_residue_vector_at p D Y l hp hl)) (.eqRefl p))
  exact (pack_residue_vector_at p D Z l hp hl).eqTrans
    ((congrAp2 remF hz (.eqRefl p)).eqTrans ((rem_rem' _ pos).eqTrans
      ((rem_add_rems _ _ pos).eqTrans read.eqSymm)))

theorem pack_added (p D X Y Z : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hz : Γ ⊢[PRAAx] addedCoordinates p D X Y Z) :
    Γ ⊢[PRAAx] packResidueVector p D Z ≐
      WordField.plus p D (packResidueVector p D X) (packResidueVector p D Y) := by
  have bound := padd_low hp (pack_residue_vector_lt p D X hp)
    (pack_residue_vector_lt p D Y hp) (WordField.fits D)
  refine word_ext hp (pack_residue_vector_lt p D Z hp) bound ?_
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have hl : Δ ⊢[PRAAx] lt (var 0) (Syn.shift D) := Prf.hyp0
  simpa only [Syn.shift,subst_packResidueVector,WordField.subst_plus] using
    add_digit (Syn.shift p) (Syn.shift D) (Syn.shift X) (Syn.shift Y) (Syn.shift Z)
      (var 0) (Order.shift_one_le hp).wk hl (hz.allOpen.wk.impE hl)

theorem pack_sum_vector (p d X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] packResidueVector p d (sumVector p d X Y) ≐
      WordField.plus p d (packResidueVector p d X) (packResidueVector p d Y) := by
  refine pack_added p d X Y _ hp ?_
  unfold addedCoordinates
  ipra_enter [hl]
  exact sum_vector_at _ _ _ _ _ hl

theorem monic_product_code_eq_mul (p d R A B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hR : Γ ⊢[PRAAx] lt R (pw p d)) :
    Γ ⊢[PRAAx] monicProductCode p d R A B ≐
      WordField.mul p d R (packResidueVector p d A) (packResidueVector p d B) := by
  have pos := le_trans Common.one_le_two hp
  have wide := le_trans (le_add_right (d+d) d) (WordField.wide d (Γ := Γ))
  have low := pmul_low pos (pack_residue_vector_lt p d A pos)
    (pack_residue_vector_lt p d B pos) wide
  have same := pmul_widen p (d+d) (WordField.width d) _ _ pos wide low
  exact (rmod_congr_arg same).eqTrans
    (monic_remainder_widen p d R (d+d) (WordField.width d) _ hp hR (le_add_right d d) wide low).eqSymm

#print axioms pack_added
#print axioms pack_sum_vector
#print axioms monic_product_code_eq_mul

end LeanProofs.IPRA.Algebra.FiniteFields
