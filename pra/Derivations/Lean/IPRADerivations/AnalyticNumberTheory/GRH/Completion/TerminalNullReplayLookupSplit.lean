import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousFiber

/-! Split the address test into a test for the site and row and one for the source column. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex slotSite address subst_address subst_slotSite subst_slotRow
  source_address_injective linear_bounds address_lt)
open VectorGrid (read_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem address_test (r s m a t : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] eqb (r*m+t) (s*m+a) ≐ eqb r s * eqb a t := by
  ipra_cases (eq_or_ne a t) as [hit,miss] with [ha,ht]
  · ipra_rw [eqb_of_eq hit,Common.mul_one_right] using [subst_eqb]
    ipra_cases (eq_or_ne r s) as [same,diff] with [ha,ht,hit]
    · exact (eqb_of_eq (congrAdd (congrMul same (.eqRefl _)) hit.eqSymm)).eqTrans
        (eqb_of_eq same).eqSymm
    · exact (eqb_of_ne (.impI (diff.wk.impE
        (source_address_injective _ _ _ _ _ ha.wk ht.wk Prf.hyp0).andE₁))).eqTrans
        (eqb_of_ne diff).eqSymm
  · have ne : _ ⊢[PRAAx] neg (r*m+t ≐ s*m+a) :=
      .impI (miss.wk.impE (source_address_injective _ _ _ _ _ ha.wk ht.wk Prf.hyp0).andE₂)
    ipra_rw [eqb_of_ne miss,mul_zero,eqb_of_ne ne]

theorem selected_source (b m i R l s r a t : PTm n)
    (hb : Γ ⊢[PRAAx] lt (MinorSubst.slotRow b i) b) (hr : Γ ⊢[PRAAx] lt r b)
    (ha : Γ ⊢[PRAAx] lt a m) (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] inst3 selected t (address b m s r a) (data b m i R l) ≐
      eqb a t * (eqb (slotSite b i) s * eqb (MinorSubst.slotRow b i) r * cell R a l) := by
  refine (selected_at _ _ _ _ _ _ _).eqTrans ?_
  unfold linearIndex address
  ipra_rw [address_test _ _ _ _ _ ha ht, address_test _ _ _ _ _ hr hb,
    EulerProduct.eqb_comm' r (MinorSubst.slotRow b i)]
  ipra_cases (eq_or_ne a t) as [hit,miss]
  · ipra_rw [hit] using [subst_eqb,subst_cell]
    ipra_ring
  · ipra_rw [eqb_of_ne miss,mul_zero,zero_mul,zero_mul]

#print axioms address_test
#print axioms selected_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
