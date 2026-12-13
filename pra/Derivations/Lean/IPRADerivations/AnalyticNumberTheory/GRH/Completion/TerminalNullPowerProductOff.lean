import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerProductTotals
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstHomogeneity

/-! An exponent outside the homogeneous degree receives no terms in any source column, even before reducing the coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (address subst_address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open MinorSubst (degreeWord subst_degreeWord)
open HeckeColengthResidueSums (coordinate_body_at)

theorem partial_off_grade (d N P k j l : PTm n)
    (h : Γ ⊢[PRAAx] homogeneous d N P k)
    (miss : Γ ⊢[PRAAx] neg (degreeWord d N j k)) :
    Γ ⊢[PRAAx] partialSum P l (count P) j ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi] with [h,miss] using [subst_homogeneous,subst_count,subst_degreeWord]
  ipra_scope i sh Δ shifting [P,j]
  have ne : Δ ⊢[PRAAx] neg (exponent P' i ≐ j') := by
    ipra_enter [e] with [h,miss,hi]
    apply miss.impE
    ipra_rw [e.eqSymm] using [subst_degreeWord]
    exact word_at _ _ _ _ _ h hi
  exact (coordinate_body_at _ _ _ _ _).eqTrans
    (mul_eq_zero_of_left ((selector_at _ _ _).eqTrans (eqb_of_ne ne)))

theorem homogeneous_pair (p F S H M d N i u k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] homogeneous d N
      (product p F S H (power p F S H (linear M d N i) k) (linear M d N u)) (succ k) := by
  have step : Γ ⊢[PRAAx] succ k ≐ k + one := by ipra_ring
  have h := homogeneous_power p F S H M d N i k (le_trans (le_succ_self _) hk)
  have g := homogeneous_linear M d N u (le_trans (Common.one_le_succ _) hk)
  ipra_rw [step] using [subst_homogeneous]
  exact homogeneous_product _ _ _ _ _ _ _ _ _ _ h g (le_congr step (.eqRefl _) hk)

theorem product_total_off_degree (p F S H M d N b m s t r k j l : PTm n)
    (hk : Γ ⊢[PRAAx] lt k d) (miss : Γ ⊢[PRAAx] neg (degreeWord d N j (succ k))) :
    Γ ⊢[PRAAx] productTotal p F S H M d N b m s t r k j l ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_ha] with [hk,miss] using [subst_productData,subst_degreeWord]
  refine (product_total_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact partial_off_grade _ _ _ _ _ _ (homogeneous_pair _ _ _ _ _ _ _ _ _ _ hk) miss

#print axioms partial_off_grade
#print axioms homogeneous_pair
#print axioms product_total_off_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
