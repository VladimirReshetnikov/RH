import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialExpansion
import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialZero
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProjectedRecurrence

/-! # The projected Newton recurrence in the cyclic ring

Reading at fixed degrees lets ordinary finite ring calculations
produce identities of the iPRA vectors. The modulus stays variable. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis.RationalAlgebra (add_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry_congr)
open LeanProofs.IPRA.PTm (num)
open Ramanujan (rationalProjector rationalProjector_fixed)
open CyclicRing
  (Carrier ofVector of_add of_congr of_product of_entries subst_convolution convolution_at of_convolution
   of_phase_binomial_zero)

variable {n : ℕ} (Γ : List (Fm PTm n))

def q (N : PTm n) (m : ℕ) : Carrier Γ N := ofVector Γ N (inst2 series (num m) N)

theorem q_eq (N : PTm n) (m : ℕ) :
    q Γ N m = ofVector Γ N (projected N (num m)) :=
  of_congr Γ N (series_at _ _)

theorem q_fixed (N : PTm n) (m : ℕ) :
    ofVector Γ N (rationalProjector N) * q Γ N m = q Γ N m := by
  rw [q_eq,← of_product]
  exact of_congr Γ N (rationalProjector_fixed N (vector N (num m)))

variable {Γ} {N : PTm n}

theorem q_zero (hn : Γ ⊢[PRAAx] le two N) :
    q Γ N 0 = ofVector Γ N (rationalProjector N) +
      ofVector Γ N (rationalBasis N one) * q Γ N 0 := by
  unfold q
  change ofVector Γ N (inst2 series zero N) = _
  rw [of_congr Γ N ((series_at N zero).eqTrans (projected_zero hn)),of_add,of_phase_binomial_zero]
  rfl

theorem row (hn : Γ ⊢[PRAAx] le two N) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), (m.choose j : Carrier Γ N) * (q Γ N j * q Γ N (m-j)) =
      q Γ N (m+1) + q Γ N m := by
  unfold q
  rw [← of_convolution,← of_add]
  refine of_entries ?_
  ipra_bind c hc with [hn] shifting [N] using
    [subst_convolution,subst_rationalAdd,subst_inst2,PTm.subst_num]
  exact ipra_chain [convolution_at series series (num m) N' N' hc, quadratic (num m) hn hc,
    ← add_congr (entry_congr (series_at N' (num (m+1))) (.eqRefl c))
      (entry_congr (series_at N' (num m)) (.eqRefl c)),
    ← rational_add_at _ _ _ _ hc]

#print axioms q_eq
#print axioms q_fixed
#print axioms q_zero
#print axioms row

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
