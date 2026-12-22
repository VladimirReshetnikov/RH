import IPRADerivations.Core.SumLemmas

/-! # Bounded sums with independent parameters

The projections in PairedSum let two summands share a single data term.
A pointwise split gives additivity even when all three parameters differ.
The same construction sums two or four terms with independent scales. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.PairedSum

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm

section

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem left_data_at (t : PTm 2) (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (fstB t) i (pairT x y) ≐ inst2 t i x := by
  rw [inst2_fstB]
  exact congrInst2 t (.eqRefl i) (fst_pair x y)

theorem right_data_at (t : PTm 2) (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (sndB t) i (pairT x y) ≐ inst2 t i y := by
  rw [inst2_sndB]
  exact congrInst2 t (.eqRefl i) (snd_pair x y)

private theorem shift_data_pair (x y : PTm n) :
    Syn.shift (pairT x y) = pairT (Syn.shift x) (Syn.shift y) := by simp [Syn.shift]

/-- Sum a pointwise identity f(i, x) = g(i, y) + h(i, z) below N. -/
theorem sum_add_of {f g h : PTm 2} {x y z N : PTm n}
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y) + inst2 h (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF g) N y + ap2 (sumF h) N z := by
  refine Prf.eqTrans ?_ (sum_mix g h N y z)
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  rw [shift_data_pair]
  exact (hp.allOpen.wk.impE Prf.hyp0).eqTrans (mix_at g h _ _ _).eqSymm

end

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- `K f(i, x) + K' f'(i, x')`, read at `⟨⟨K, x⟩, ⟨K', x'⟩⟩` (two scaled bodies with one parameter). -/
def scale2B (f f' : PTm 2) : PTm 2 :=
  mixB (scaleB f) (scaleB f')

theorem scale2_at (f f' : PTm 2) (i K x K' x' : PTm k) :
    Γ ⊢[PRAAx] inst2 (scale2B f f') i (pairT (pairT K x) (pairT K' x')) ≐
      K * inst2 f i x + K' * inst2 f' i x' :=
  (mix_at (scaleB f) (scaleB f') i (pairT K x) (pairT K' x')).eqTrans
    (congrAdd (scale_at f i K x) (scale_at f' i K' x'))

theorem sum_scale2 (f g : PTm 2) (N A x B y : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (scale2B f g)) N (pairT (pairT A x) (pairT B y)) ≐
      A * ap2 (sumF f) N x + B * ap2 (sumF g) N y :=
  (sum_mix (scaleB f) (scaleB g) N (pairT A x) (pairT B y)).eqTrans
    (congrAdd (sum_scale f N A x) (sum_scale g N B y))

/-- Sum a pointwise identity with two scaled terms and independent parameters. -/
theorem sum_scale2_of (h f1 f2 : PTm 2) {N z K1 x1 K2 x2 : PTm k}
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 h (var 0) (Syn.shift z) ≐
      Syn.shift K1 * inst2 f1 (var 0) (Syn.shift x1) + Syn.shift K2 * inst2 f2 (var 0) (Syn.shift x2)))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N z ≐ K1 * ap2 (sumF f1) N x1 + K2 * ap2 (sumF f2) N x2 := by
  refine (sum_congr_bounded h (scale2B f1 f2) z (pairT (pairT K1 x1) (pairT K2 x2)) N
    (.allI (.impI ?_))).eqTrans (sum_scale2 f1 f2 N K1 x1 K2 x2)
  simp only [shift_data_pair]
  exact (hp.allOpen.wk.impE Prf.hyp0).eqTrans
    (scale2_at f1 f2 (var 0) (Syn.shift K1) (Syn.shift x1) (Syn.shift K2) (Syn.shift x2)).eqSymm

/-- Sum a pointwise identity with four scaled terms and independent parameters. -/
theorem sum_scale4_of (h f0 f1 f2 f3 : PTm 2) {N z K0 x0 K1 x1 K2 x2 K3 x3 : PTm k}
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 h (var 0) (Syn.shift z) ≐
      Syn.shift K0 * inst2 f0 (var 0) (Syn.shift x0) + Syn.shift K1 * inst2 f1 (var 0) (Syn.shift x1) +
        Syn.shift K2 * inst2 f2 (var 0) (Syn.shift x2) + Syn.shift K3 * inst2 f3 (var 0) (Syn.shift x3)))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N z ≐
      K0 * ap2 (sumF f0) N x0 + K1 * ap2 (sumF f1) N x1 + K2 * ap2 (sumF f2) N x2 + K3 * ap2 (sumF f3) N x3 := by
  refine (sum_add_of (f := h) (g := scale2B f0 f1) (h := scale2B f2 f3)
    (x := z) (y := pairT (pairT K0 x0) (pairT K1 x1)) (z := pairT (pairT K2 x2) (pairT K3 x3)) (N := N)
    (.allI (.impI ?_))).eqTrans
      ((congrAdd (sum_scale2 f0 f1 N K0 x0 K1 x1) (sum_scale2 f2 f3 N K2 x2 K3 x3)).eqTrans (add_assoc _ _ _).eqSymm)
  simp only [shift_data_pair]
  exact (hp.allOpen.wk.impE Prf.hyp0).eqTrans ((add_assoc _ _ _).eqTrans
    (congrAdd (scale2_at f0 f1 (var 0) (Syn.shift K0) (Syn.shift x0) (Syn.shift K1) (Syn.shift x1)).eqSymm
      (scale2_at f2 f3 (var 0) (Syn.shift K2) (Syn.shift x2) (Syn.shift K3) (Syn.shift x3)).eqSymm))

#print axioms sum_scale2_of
#print axioms sum_scale4_of
#print axioms left_data_at
#print axioms right_data_at
#print axioms sum_add_of

end LeanProofs.IPRA.PairedSum
