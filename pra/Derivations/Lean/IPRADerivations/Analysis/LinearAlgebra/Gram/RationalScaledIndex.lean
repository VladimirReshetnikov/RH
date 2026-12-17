import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftEstimate

/-! # Discriminant bound from separate index and ambient estimates -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open PairedDiscriminants (magnitude)
open RationalArgmin (denominator_positive)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J D E δ T L : PTm n}

theorem scaled_index (nz : Γ ⊢[PRAAx] nonzero J)
    (eq : Γ ⊢[PRAAx] indexEquation J D E δ)
    (h : Γ ⊢[PRAAx] le (T * denominatorOf J) (magnitude J))
    (cap : Γ ⊢[PRAAx] le (magnitude E) (pw L two * denominatorOf E)) :
    Γ ⊢[PRAAx] le (pw T two * magnitude D) (pw (δ*L) two * denominatorOf D) := by
  change Γ ⊢[PRAAx] le one (magnitude J) at nz
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (pw_one_le nz two) (denominator_positive E))
  have sq := le_congr (pw_mul_bases T (denominatorOf J) two) (.eqRefl _) (pw_le_pw two h)
  have bound := mul_le_mul_right (pw δ two * denominatorOf D) (Common.mul_le_mul sq cap)
  unfold indexEquation at eq
  have scale := congrMul (.eqRefl (pw T two)) eq
  have product := congrMul (.eqRefl (pw (magnitude J) two * denominatorOf E))
    (congrMul (pw_mul_bases (Γ := Γ) δ L two) (.eqRefl (denominatorOf D)))
  exact le_congr (Prf.eqTrans (by ipra_ring) (scale.eqSymm.eqTrans (by ipra_ring)))
    (Prf.eqTrans (by ipra_ring) product.eqSymm) bound

/-- Keep the determinant of the remaining integral pairing in the
ambient estimate, then cancel it against the exact section index. -/
theorem scaled_section_index {P : PTm n} (nz : Γ ⊢[PRAAx] nonzero J)
    (eq : Γ ⊢[PRAAx] indexEquation J D E δ)
    (pos : Γ ⊢[PRAAx] le one P)
    (fac : Γ ⊢[PRAAx] T*P*denominatorOf J ≐ magnitude J)
    (cap : Γ ⊢[PRAAx] le (magnitude E) (pw L two * pw P two * denominatorOf E)) :
    Γ ⊢[PRAAx] le (pw T two * magnitude D) (pw (δ*L) two * denominatorOf D) := by
  have bound := le_congr (.eqRefl _) (congrMul (pw_mul_bases L P two).eqSymm (.eqRefl _)) cap
  have result := scaled_index (T := T*P) nz eq (le_congr fac.eqSymm (.eqRefl _) (le_refl _)) bound
  apply Common.mul_cancel_le (pw_one_le pos two)
  refine le_congr ?_ ?_ result
  · exact (congrMul (pw_mul_bases T P two) (.eqRefl _)).eqTrans (by ipra_ring)
  · have split : Γ ⊢[PRAAx] pw (δ*(L*P)) two ≐ pw (δ*L) two * pw P two := by
      ipra_rw [← mul_assoc δ L P]
      exact pw_mul_bases (δ*L) P two
    exact (congrMul split (.eqRefl _)).eqTrans (by ipra_ring)

#print axioms scaled_index
#print axioms scaled_section_index

end LeanProofs.IPRA.Analysis.RationalMetricGraph
