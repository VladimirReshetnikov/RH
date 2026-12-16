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

#print axioms scaled_index

end LeanProofs.IPRA.Analysis.RationalMetricGraph
