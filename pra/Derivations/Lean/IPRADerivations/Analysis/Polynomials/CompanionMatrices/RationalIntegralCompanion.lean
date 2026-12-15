import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPolynomialMultiplicationMatrixGaussianEmbedding
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralBuffers
import IPRADerivations.Core.SpecializeTactic

/-! Integrality of a vector of scalar coefficients survives the
companion action for a monic polynomial integral at the same prime. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.Analysis.RationalIntegralCompanion

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape row_shape_at subst_rowShape)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_add integral_negative)
open RationalPolynomialBuffersGaussianEmbedding (zeros_lookup pad_lookup pad_coefficient_after)
open RationalPolynomialMonicCompanionGaussianEmbedding (normalizedRow subst_normalizedRow
  nextRow next_inside next_outside next_length shiftedRow productRow difference_lookup
  companion companion_lookup)
open RationalPolynomialMultiplicationMatrixGaussianEmbedding (normalizedRows normalized_rows_lookup)
open RationalIntegralBuffers (transfer coefficients integer scale convolution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (p F m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ integral (Syn.shift p) (cell (Syn.shift F) (var 0) zero))

ipra_subst rows [subst_lt,subst_integral,subst_cell,Syn.subst_shift,Syn.shift_subst]

theorem get (p F m r : PTm n) (h : Γ ⊢[PRAAx] rows p F m) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] integral p (cell F r zero) := by
  ipra_specialize h at r as v with [hr] using [rows,subst_integral,subst_cell]
  exact v

theorem normalized (p F m r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] rows p F m) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] integral p (entry (normalizedRow (entry F r)) zero) :=
  scale _ _ _ _ hp (integer _ _ hp) (get _ _ _ _ h hr)
    (le_congr (.eqRefl _) (row_shape_at _ _ _ _ hF hr).eqSymm (le_refl one))

theorem single (p C : PTm n) (h : Γ ⊢[PRAAx] integral p (entry C zero)) :
    Γ ⊢[PRAAx] coefficients p C one := by
  unfold coefficients
  ipra_enter [hi] with [h] using [subst_integral,subst_entry]
  exact transfer _ (entry_congr (.eqRefl _) (le_antisymm (Common.le_of_lt_succ hi) (zero_le _))) h

theorem base (p G m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (h : Γ ⊢[PRAAx] rows p G m) : Γ ⊢[PRAAx] rows p (normalizedRows G m) m := by
  unfold rows
  ipra_enter [hr] with [hp,hG,h] using [Fermat.subst_prime,subst_rowShape,subst_rows]
  exact transfer _ (entry_congr (normalized_rows_lookup _ _ _ hr) (.eqRefl _)) (normalized _ _ _ _ hp hG h hr)

theorem shifted (p G m r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (h : Γ ⊢[PRAAx] rows p G m) :
    Γ ⊢[PRAAx] integral p (entry (shiftedRow G m zero zero r) zero) := by
  let C := nextRow G m zero r
  have len : Γ ⊢[PRAAx] zero+length C ≐ one :=
    (zero_add _).eqTrans (next_length G m zero r hG)
  have e := (pad_lookup C zero zero (le_congr (.eqRefl _) len.eqSymm (le_refl one))).eqTrans
    ((pad_coefficient_after C zero zero (le_refl _)).eqTrans (entry_congr (.eqRefl _) (monus_self zero)))
  refine transfer _ e ?_
  ipra_cases (lt_or_le (succ r) m) as [inside,outside] with [hp,hG,h]
  · exact transfer _ (entry_congr (next_inside _ _ _ _ inside) (.eqRefl _))
      (normalized _ _ _ _ hp hG h inside)
  · exact transfer _ ((entry_congr (next_outside _ _ _ _ outside) (.eqRefl _)).eqTrans
      (zeros_lookup one zero (le_refl one))) (integer _ _ hp)

theorem advance (p F G m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (g : Γ ⊢[PRAAx] rows p G m) :
    Γ ⊢[PRAAx] rows p (companion F G m zero zero) m := by
  unfold rows
  ipra_enter [hr] with [hp,hm,hF,hG,f,g] using [Fermat.subst_prime,subst_rowShape,subst_rows]
  ipra_scope r sh Δ shifting [p,F,G,m]
  have read := (entry_congr (companion_lookup F' G' m' zero zero r hr) (.eqRefl zero)).eqTrans
    (difference_lookup _ _ _ _ (le_congr (.eqRefl _) (congrSucc (zero_add zero)).eqSymm (le_refl one)))
  have product : Δ ⊢[PRAAx] integral p' (entry (productRow F' G' zero zero r) zero) :=
    convolution _ _ _ zero zero zero hp (single _ _ (normalized p' G' m' zero hp hG g hm))
      (single _ _ (normalized _ _ _ _ hp hF f hr)) (zero_le _)
  exact transfer _ read (integral_add _ _ _ hp (shifted p' G' m' r hp hG g)
    (integral_negative _ _ hp product))

#print axioms base
#print axioms advance

end LeanProofs.IPRA.Analysis.RationalIntegralCompanion
