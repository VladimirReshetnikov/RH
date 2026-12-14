import IPRADerivations.Algebra.FiniteSeries.EvenMonomialSum
import IPRADerivations.Core.Parity

/-! # Compare a monomial sum to a table with zero odd rows

The sum uses the even entries of the given table. The last
summation index is the quotient of the maximum degree by two. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def evenRead : PTm 2 := entry (var 1) (var 0 + var 0)

omit [Coefficients] in
theorem even_read (j A : PTm n) :
    Γ ⊢[PRAAx] inst2 evenRead j A ≐ entry A (j+j) := by
  ipra_eval [evenRead,subst_entry]

omit [Coefficients] in
theorem double_index (j : PTm n) :
    Γ ⊢[PRAAx] two*j ≐ j+j := by ipra_ring

theorem jet_sum_even_read (f : PTm 2) (q F d B A i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i (succ d))
    (rows : Γ ⊢[PRAAx] evenMonomials f evenRead q F (succ d) (quo d two) B A)
    (norm : Γ ⊢[PRAAx] coeffScale q F one (entry A i) ≐ entry A i)
    (odd : Γ ⊢[PRAAx] i ≐ succ (half i + half i) ⟶ entry A i ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (jetSum f q F (succ d) (succ (quo d two)) B) i ≐ entry A i := by
  have split := even_or_odd (Γ := Γ) i
  have cases : Γ ⊢[PRAAx] (i ≐ half i + half i) ⋎ (i ≐ succ (half i + half i)) :=
    .orE split (.orI₁ (Prf.hyp0.eqTrans (double_index _)))
      (.orI₂ (Prf.hyp0.eqTrans ((congrAdd (double_index _) (.eqRefl _)).eqTrans
        (succ_eq_add_one _).eqSymm)))
  ipra_cases cases as [he,ho] with [hq,hi,rows,norm,odd]
  · have live := lt_congr he (.eqRefl _) hi
    have bound := Division.le_quo_of_mul_le (.eqRefl two)
      (le_congr (double_index _).eqSymm (.eqRefl _) (Common.le_of_lt_succ live))
    have eq := (even_read (half i) A).eqTrans (entry_congr (.eqRefl _) he.eqSymm)
    have fixed := (scalar_right_congr _ _ _ eq).eqTrans (norm.eqTrans eq.eqSymm)
    exact (entry_congr (.eqRefl _) he).eqTrans
      ((jet_sum_even_fixed f evenRead _ _ _ _ _ _ _ hq bound live rows fixed).eqTrans eq)
  · have live := lt_congr ho (.eqRefl _) hi
    exact (entry_congr (.eqRefl _) ho).eqTrans
      ((jet_sum_odd f evenRead _ _ _ _ _ _ _ live rows).eqTrans (odd.impE ho).eqSymm)

#print axioms even_read
#print axioms double_index
#print axioms jet_sum_even_read

end LeanProofs.IPRA.Algebra.FiniteSeries
