import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CyclicProjector
import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Foundations.SignedDotProduct

/-! # Ramanujan trace pairing on a power basis

The row parameter pairs the exponent with the conductor. A signed dot
product can restrict the column count to the degree of the power basis.
The entry and symmetry laws hold for arbitrary exponents. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ShiftedDivisors

open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)

theorem modSub_neg (P i j : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] modSub P zero (modSub P i j) ≐ modSub P j i := by
  have hp := Common.pos_of_one_le hP
  let a := modSub P i j
  let b := modSub P j i
  have hz : Γ ⊢[PRAAx] rem (a + b) P ≐ rem zero P := by
    apply rem_cancel_left (c := j) hp
    exact (congrAp2 remF (add_assoc j a b).eqSymm (.eqRefl P)).eqTrans
      ((rem_add_congr hp (rem_add_modSub hp i j) (.eqRefl (rem b P))).eqTrans
        ((rem_add_modSub hp j i).eqTrans (congrAp2 remF (add_zero j) (.eqRefl P)).eqSymm))
  have e := rem_cancel_left hp ((rem_add_modSub hp zero a).eqTrans hz.eqSymm)
  exact (Division.div_mod_of_lt hp (modSub_lt hp zero a)).andE₂.eqSymm.eqTrans
    (e.eqTrans (Division.div_mod_of_lt hp (modSub_lt hp j i)).andE₂)

end ShiftedDivisors

namespace Ramanujan

open ShiftedDivisors (modSub subst_modSub modSub_neg)

/-- Row `i` has parameter `pairT i P` and column `j` has value `c_P(i-j)`. -/
def traceKernel : ZB :=
  ZB.bundle (k := 1) (signed (var 2) (modSub (var 2) (var 1) (var 0)))

theorem traceKernel_at (P i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (traceKernel.val j (pairT i P)) (signed P (modSub P i j)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 1)
    (signed (var 2) (modSub (var 2) (var 1) (var 0))) j ![i,P]
  rw [subst_signed,subst_modSub] at h
  exact h

theorem signed_modSub_symm (P i j : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] ZT.eq (signed P (modSub P i j)) (signed P (modSub P j i)) := by
  refine ZT.eq_trans (ZT.eq_symm (signed_modSub_zero hP (modSub P i j))) ?_
  have e := congrPairT (Prf.eqRefl P) (modSub_neg P i j hP)
  exact ZT.eq_of_parts (congrAp2 _ (.eqRefl _) e) (congrAp2 _ (.eqRefl _) e)

theorem traceKernel_symm (P i j : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] ZT.eq (traceKernel.val j (pairT i P)) (traceKernel.val i (pairT j P)) :=
  ZT.eq_trans (traceKernel_at P i j)
    (ZT.eq_trans (signed_modSub_symm P i j hP) (ZT.eq_symm (traceKernel_at P j i)))

#print axioms ShiftedDivisors.modSub_neg
#print axioms traceKernel_at
#print axioms signed_modSub_symm
#print axioms traceKernel_symm

end Ramanujan
end LeanProofs.IPRA.AnalyticNumberTheory
