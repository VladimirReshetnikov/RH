import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularWords
import IPRADerivations.Foundations.FilteredEnumeration

/-! Split the ambient list at a total test. Retain nonzero
values in the singular list and zero values in its complement.
The two sizes add to the number of input words. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec rank_zero rank_succ)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)
open LeanProofs.IPRA.Signum (sg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def opposite (K : PTm 2) : PTm 2 := eqb K zero

def size (K : PTm 2) (P z : PTm n) := rank K P z

ipra_subst size [rank,subst_ap2]

theorem partition_entry (K : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] sg (inst2 (opposite K) i z) + sg (inst2 K i z) ≐ one := by
  have e : inst2 (opposite K) i z = eqb (inst2 K i z) zero := by simp [opposite,inst2]
  rw [e]
  ipra_cases (eq_or_ne (inst2 K i z) zero) as [h,h]
  · have nz : _ ⊢[PRAAx] neg (eqb (inst2 K i z) zero ≐ zero) :=
      .impI (one_ne_zero _ ((eqb_of_eq h.wk).eqSymm.eqTrans .hyp0))
    exact (congrAdd (sg_of_ne nz) (sg_of_zero h)).eqTrans (add_zero _)
  · exact (congrAdd (sg_of_zero (eqb_of_ne h)) (sg_of_ne h)).eqTrans (zero_add _)

theorem partition (K : PTm 2) (P z : PTm n) :
    Γ ⊢[PRAAx] size (opposite K) P z + size K P z ≐ P := by
  ipra_induct P using [subst_size]
  · exact (congrAdd (rank_zero _ _) (rank_zero _ _)).eqTrans (zero_add _)
  · ipra_step [ih] using [subst_size]
    ipra_scope i sh Δ
    have e := partition_entry (Γ := Δ) K (var 0) (Syn.shift z)
    refine (congrAdd (rank_succ _ _ _) (rank_succ _ _ _)).eqTrans ?_
    refine Prf.eqTrans ?_ ((congrAdd ih e).eqTrans (succ_eq_add_one _).eqSymm)
    simp only [size,Syn.shift]
    ipra_ring

#print axioms partition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
