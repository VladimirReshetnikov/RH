import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalCompanion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedConvolution

/-! Only the moving vector carries the local multiplier. The coefficients
of the monic relation stay unscaled throughout the companion action. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedCompanion

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape row_shape_at subst_rowShape)
open Primes (prime)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open RationalArithmetic (multiply product_denominator_positive)
open RationalGaussianEmbedding (embed embed_canonical embed_multiply embed_one scalarOne)
open RationalNormalForm (normalize_well_formed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalPolynomialBuffersGaussianEmbedding (zeros_lookup pad_lookup pad_coefficient_after)
open RationalPolynomialMonicCompanionGaussianEmbedding (normalizedRow subst_normalizedRow
  nextRow next_inside next_outside next_length shiftedRow productRow difference_lookup
  companion companion_lookup)
open RationalPolynomialMultiplicationMatrixGaussianEmbedding (normalizedRows normalized_rows_lookup)
open TerminalLocalCoefficient (transfer integer)
open TerminalWeightedLocal (weighted subst_weighted congr empty ordinary)
open TerminalWeightedConvolution (scale single convolution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (p c F m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ weighted (Syn.shift p) (Syn.shift c) (cell (Syn.shift F) (var 0) zero))

ipra_subst rows [subst_lt,subst_weighted,subst_cell,Syn.subst_shift,Syn.shift_subst]

theorem get (p c F m r : PTm n) (h : Γ ⊢[PRAAx] rows p c F m) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] weighted p c (cell F r zero) := by
  ipra_specialize h at r as v with [hr] using [rows,subst_weighted,subst_cell]
  exact v

theorem normalized (p c F m r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] rows p c F m) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] weighted p c (entry (normalizedRow (entry F r)) zero) :=
  scale _ _ _ _ _ hp (integer _ _ hp) (get _ _ _ _ _ h hr)
    (le_congr (.eqRefl _) (row_shape_at _ _ _ _ hF hr).eqSymm (le_refl one))

theorem base (p c G m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (h : Γ ⊢[PRAAx] rows p c G m) : Γ ⊢[PRAAx] rows p c (normalizedRows G m) m := by
  unfold rows
  ipra_enter [hr] with [hp,hG,h] using [Fermat.subst_prime,subst_rowShape,subst_rows]
  exact congr _ (.eqRefl _) (entry_congr (normalized_rows_lookup _ _ _ hr) (.eqRefl _)) (normalized _ _ _ _ _ hp hG h hr)

theorem shifted (p c G m r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (h : Γ ⊢[PRAAx] rows p c G m) :
    Γ ⊢[PRAAx] weighted p c (entry (shiftedRow G m zero zero r) zero) := by
  let C := nextRow G m zero r
  have len : Γ ⊢[PRAAx] zero+length C ≐ one :=
    (zero_add _).eqTrans (next_length G m zero r hG)
  have e := (pad_lookup C zero zero (le_congr (.eqRefl _) len.eqSymm (le_refl one))).eqTrans
    ((pad_coefficient_after C zero zero (le_refl _)).eqTrans (entry_congr (.eqRefl _) (monus_self zero)))
  refine congr _ (.eqRefl _) e ?_
  ipra_cases (lt_or_le (succ r) m) as [inside,outside] with [hp,hG,h]
  · exact congr _ (.eqRefl _) (entry_congr (next_inside _ _ _ _ inside) (.eqRefl _))
      (normalized _ _ _ _ _ hp hG h inside)
  · exact congr _ (.eqRefl _) ((entry_congr (next_outside _ _ _ _ outside) (.eqRefl _)).eqTrans
      (zeros_lookup one zero (le_refl one))) (empty _ _ hp)

theorem strip (p c x : PTm n) (h : Γ ⊢[PRAAx] weighted p (multiply c scalarOne) x) :
    Γ ⊢[PRAAx] weighted p c x := by
  have e : Γ ⊢[PRAAx] embed (multiply c scalarOne) ≐ embed c :=
    (embed_multiply _ _).eqTrans
      ((qmul_congr (.eqRefl _) embed_one).eqTrans (qmul_one_right _ (embed_canonical _)))
  refine transfer _ ?_ h
  exact canonical_equal_of_embedding _ _ (normalize_well_formed _ _ (product_denominator_positive _ _))
    (normalize_well_formed _ _ (product_denominator_positive _ _)) ((embed_multiply _ _).eqTrans
      ((qmul_congr e.eqSymm (.eqRefl _)).eqTrans (embed_multiply _ _).eqSymm))

theorem advance (p c F G m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] TerminalLocalCompanion.rows p F m) (g : Γ ⊢[PRAAx] rows p c G m) :
    Γ ⊢[PRAAx] rows p c (companion F G m zero zero) m := by
  unfold rows
  ipra_enter [hr] with [hp,hm,hF,hG,f,g] using [Fermat.subst_prime,subst_rowShape,subst_rows,TerminalLocalCompanion.subst_rows]
  ipra_scope r sh Δ shifting [p,c,F,G,m]
  have read := (entry_congr (companion_lookup F' G' m' zero zero r hr) (.eqRefl zero)).eqTrans
    (difference_lookup _ _ _ _ (le_congr (.eqRefl _) (congrSucc (zero_add zero)).eqSymm (le_refl one)))
  have prod : Δ ⊢[PRAAx] weighted p' (multiply c' scalarOne) (entry (productRow F' G' zero zero r) zero) :=
    convolution _ _ _ _ _ zero zero zero hp (single _ _ _ (normalized p' c' G' m' zero hp hG g hm))
      (single _ _ _ (ordinary _ _ hp (TerminalLocalCompanion.normalized _ _ _ _ hp hF f hr))) (zero_le _)
  exact congr _ (.eqRefl _) read (TerminalWeightedLocal.sum _ _ _ _ hp (shifted p' c' G' m' r hp hG g)
    (TerminalWeightedLocal.negate _ _ _ hp (strip _ _ _ prod)))

#print axioms base
#print axioms advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedCompanion
