import IPRADerivations.Core.SumLemmas

/-! # Bounded sums with independent parameters

The projections in PairedSum let two summands share a single data term.
A pointwise split gives additivity even when all three parameters differ. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.PairedSum

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem left_data_at (t : PTm 2) (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (fstB t) i (pairT x y) ≐ inst2 t i x := by
  rw [inst2_fstB]
  exact congrInst2 t (.eqRefl i) (fst_pair x y)

theorem right_data_at (t : PTm 2) (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (sndB t) i (pairT x y) ≐ inst2 t i y := by
  rw [inst2_sndB]
  exact congrInst2 t (.eqRefl i) (snd_pair x y)

/-- Sum a pointwise identity f(i, x) = g(i, y) + h(i, z) below N. -/
theorem sum_add_of {f g h : PTm 2} {x y z N : PTm n}
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y) + inst2 h (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF g) N y + ap2 (sumF h) N z := by
  refine Prf.eqTrans ?_ (sum_mix g h N y z)
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  rw [show Syn.shift (pairT y z) = pairT (Syn.shift y) (Syn.shift z) by simp [Syn.shift]]
  exact (hp.allOpen.wk.impE Prf.hyp0).eqTrans (mix_at g h _ _ _).eqSymm

#print axioms left_data_at
#print axioms right_data_at
#print axioms sum_add_of

end LeanProofs.IPRA.PairedSum
