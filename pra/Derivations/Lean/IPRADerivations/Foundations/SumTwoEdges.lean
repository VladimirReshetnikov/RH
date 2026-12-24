import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.SpecializeTactic

/-! # Separating the first two terms of a bounded sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SumTwoEdges

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem length_eq {q : PTm n} (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] q ≐ succ (succ (monus q two)) :=
  (eq_add_of_le hq).eqTrans (by ipra_ring)

theorem edges (f : PTm 2) (x : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] ap2 (sumF f) q x ≐ inst2 f zero x + inst2 f one x +
      ap2 (sumF (shiftBody (shiftBody f))) (monus q two) x := by
  ipra_sum_shift with (length_eq hq)
  ipra_sum_shift using [inst2_shiftBody]
  exact (add_assoc _ _ _).eqSymm

private def fixedMiddle (f : PTm 2) (q x C : PTm n) :=
  Fm.all (le two (var 0) ⟶ lt (var 0) (Syn.shift q) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ Syn.shift C)
ipra_subst fixedMiddle [subst_inst2]

theorem middle_constant (f : PTm 2) (x C : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] Fm.all (le two (var 0) ⟶ lt (var 0) (Syn.shift q) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ Syn.shift C)) :
    Γ ⊢[PRAAx] ap2 (sumF f) q x ≐ inst2 f zero x + inst2 f one x + monus q two * C := by
  refine (edges f x hq).eqTrans (congrAdd (.eqRefl _) ?_)
  change Γ ⊢[PRAAx] fixedMiddle f q x C at h
  ipra_sum_const [hi] with [h, len := length_eq hq] using [inst2_shiftBody, two, subst_fixedMiddle]
  unfold fixedMiddle at h
  have upper := le_congr (.eqRefl _) len.eqSymm (Common.succ_le_succ (Common.succ_le_succ hi))
  ipra_specialize h at (succ (succ (var 0))) as step using [two]
  exact (step.impE (Common.succ_le_succ (Common.one_le_succ _))).impE upper

#print axioms edges
#print axioms middle_constant

end LeanProofs.IPRA.Foundations.SumTwoEdges
