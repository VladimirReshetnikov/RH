import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLiteralLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorColumns

/-! # The group sum of a literal packet after two address lookups -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qmul)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums (delta_body_at deltaSum)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode)
open SourceCoefficientReductionSignedScalar (signed signed_one signed_zero subst_signed)
open TerminalGeneratorCoordinate (directTerm direct_term_at)
open private direct_first direct_second from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorColumns

variable {n : ℕ} {Γ : List (Fm PTm n)} {W B m L N i H k G p j y t : PTm n}

private theorem unit_delta (t : PTm n) :
    Γ ⊢[PRAAx] signed (eqb zero t) zero ≐ delta zero t := by
  ipra_cases (eq_or_ne zero t) as [e,e]
  · ipra_rw [eqb_of_eq e] using [subst_signed]
    exact signed_one.eqTrans (delta_equal _ _ e).eqSymm
  · ipra_rw [eqb_of_ne e] using [subst_signed]
    exact signed_zero.eqTrans (delta_unequal _ _ e).eqSymm

theorem dictionary_term (labels : Γ ⊢[PRAAx] literalLabels W B L N m i)
    (hn : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] lt t G) (hy : Γ ⊢[PRAAx] lt y k)
    (h : Γ ⊢[PRAAx] fitsLiteral N (cell H (k*p+y) j)) :
    let U := direct B (literalPacket L H k G p j) k G
    Γ ⊢[PRAAx] directTerm (direct W U k G) m i y t ≐ qmul (delta zero t) (cell H (k*p+y) j) := by
  intro U
  have a := (direct_first W U ht hy).eqTrans
    (get_congr W (read_pointer B L H k G p j t y ht hy))
  have b := (direct_second W U k ht).eqTrans
    (get_congr W (read_weight B L H k G p j t ht))
  have x := literal_labels_at labels (le_trans (le_add_right _ _) h.andE₂)
    (le_trans (le_add_left _ _) h.andE₂)
  have z := literal_labels_at labels (le_trans (Common.eqb_le_one zero t) hn) (zero_le _)
  exact (qmul_congr ((target_congr m i a).eqTrans (x.eqTrans h.andE₁.eqSymm))
    ((target_congr m i b).eqTrans (z.eqTrans (unit_delta _)))).eqTrans
    ((qmul_recode_left _ _).eqTrans (qmul_commutative _ _))

theorem dictionary_sum (labels : Γ ⊢[PRAAx] literalLabels W B L N m i)
    (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] le one G) (hy : Γ ⊢[PRAAx] lt y k)
    (h : Γ ⊢[PRAAx] fitsLiteral N (cell H (k*p+y) j)) :
    let U := direct B (literalPacket L H k G p j) k G
    Γ ⊢[PRAAx] TerminalGeneratorCoordinate.direct (direct W U k G) m i y G ≐
      recode (cell H (k*p+y) j) := by
  intro U
  let a := cell H (k*p+y) j
  have sum : Γ ⊢[PRAAx] deltaSum (var 1) G zero a ≐ recode a :=
    GaussianRationalMatrixFiniteSums.sum_delta (var 1) G zero a hg
  refine Prf.eqTrans ?_ sum
  unfold TerminalGeneratorCoordinate.direct deltaSum
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [labels,hn,hy,h] using [U,a,TerminalGeneratorCoordinate.subst_data,subst_direct,
    subst_literalLabels,subst_literalPacket,subst_fitsLiteral,subst_cell]
  ipra_scope t sh Δ shifting [H,k,p,y,j]
  exact (direct_term_at _ _ _ _ _).eqTrans
    ((dictionary_term labels hn ht hy h).eqTrans
      (delta_body_at (var 1) zero t (cell H' (k'*p'+y') j')).eqSymm)

#print axioms dictionary_term
#print axioms dictionary_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
