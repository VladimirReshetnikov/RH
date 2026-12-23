import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinateBalance
import IPRADerivations.Core.Permutation
import IPRADerivations.Core.SumTactics

/-! # Counting coincidences by testing against every residue vector

Over a prime field two distinct vectors have the same reading on one
in p inputs. Counting all tests by rows and columns shows that the
fraction of identical pairs is the same in either direction. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel (count coincidence_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k N M x y z u v : PTm n} {F K L : PTm 2} {A : PTm 3}

private theorem dual_eqb (p k x y : PTm n) :
    Γ ⊢[PRAAx] eqb (dualCode p k y) (dualCode p k x) ≐ eqb x y :=
  Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE (congrPairT Prf.hyp0.eqSymm (.eqRefl _)))))
    (.impI (Prf.hyp0.fstE.eqSymm.eqTrans (fst_pair _ _)))

def coincidenceTests (F : PTm 2) (N p k x y z : PTm n) :=
  let s := fun u : PTm n => Syn.shift u
  Fm.all (lt (var 0) (s N) ⟶ inst2 F (var 0) (s z) ≐
    eqb (rem (dot (s p) (s k) (var 0) (s x)) (s p)) (rem (dot (s p) (s k) (var 0) (s y)) (s p)))

ipra_subst coincidenceTests [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_dot,rem]

theorem coincidence_count (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] N ≐ pw p k)
    (hx : Γ ⊢[PRAAx] lt x N) (hy : Γ ⊢[PRAAx] lt y N)
    (e : Γ ⊢[PRAAx] coincidenceTests F N p k x y z) :
    Γ ⊢[PRAAx] p*ap2 (sumF F) N z ≐ N + pred p * N * eqb x y := by
  have a := coordinate_balance hp (lt_congr (.eqRefl _) hn hx) (lt_congr (.eqRefl _) hn hy)
  unfold AnalyticNumberTheory.GRH.SpreadResidueKernel.balance at a
  ipra_rw [hn.eqSymm,dual_eqb] at a using [AnalyticNumberTheory.GRH.SpreadResidueKernel.subst_count]
  have r : Γ ⊢[PRAAx] ap2 (sumF F) N z ≐ count pairing N (dualCode p k x) (dualCode p k y) := by
    unfold count
    apply sum_congr_bounded
    ipra_enter [hi] using [subst_dualCode]
    refine (e.allOpen.wk.impE hi).eqTrans (Prf.eqTrans ?_ (coincidence_at _ _ _ _).eqSymm)
    exact Common.congrEqb (pairing_at _ _ _ _).eqSymm (pairing_at _ _ _ _).eqSymm
  refine add_right_cancel (c := N * eqb x y) ((congrAdd (congrMul (.eqRefl _) r) (.eqRefl _)).eqTrans
    (a.eqTrans ?_))
  have v := (Common.pos_of_two_le hp.andE₁).eqTrans (succ_eq_add_one _)
  exact (congrAdd (.eqRefl _) (congrMul (congrMul v (.eqRefl _)) (.eqRefl _))).eqTrans (by ipra_ring)

def exactTests (A K : PTm 2) (p M N z u : PTm n) :=
  let s := fun u : PTm n => Syn.shift u
  Fm.all (lt (var 0) (s M) ⟶
    s p*inst2 A (var 0) (pairT (s N) (s z)) ≐ s N + pred (s p) * s N * inst2 K (var 0) (s u))

ipra_subst exactTests [Syn.shift_subst,Syn.subst_shift,subst_inst2]

theorem exactTests_sum (e : Γ ⊢[PRAAx] exactTests F K p M N z u) :
    Γ ⊢[PRAAx] p * ap2 (sumF F) M (pairT N z) ≐ M*N + pred p * N * ap2 (sumF K) M u := by
  ipra_sum_lin on M [hi]
  exact e.allOpen.wk.impE hi

theorem kernel_balance (hp : Γ ⊢[PRAAx] le two p)
    (r : Γ ⊢[PRAAx] exactTests (oB A) K p M N z u) (c : Γ ⊢[PRAAx] exactTests (pB A) L p N M z v) :
    Γ ⊢[PRAAx] N * ap2 (sumF K) M u ≐ M * ap2 (sumF L) N v := by
  have h := (exactTests_sum r).eqSymm.eqTrans ((congrMul (.eqRefl _) (fubini A M N z)).eqTrans
    (exactTests_sum c))
  have a := Order.le_of_lt_succ (lt_congr (.eqRefl _) (Common.pos_of_two_le hp) hp)
  have same := add_left_cancel (h.eqTrans (congrAdd (mul_comm N M) (.eqRefl _)))
  exact Common.mul_cancel_eq (Common.pos_of_one_le a) ((mul_assoc _ _ _).eqSymm.eqTrans
    (same.eqTrans (mul_assoc _ _ _)))

theorem equal_kernels (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (r : Γ ⊢[PRAAx] exactTests (oB A) K p N N z u) (c : Γ ⊢[PRAAx] exactTests (pB A) L p N N z v) :
    Γ ⊢[PRAAx] ap2 (sumF K) N u ≐ ap2 (sumF L) N v :=
  Common.mul_cancel_eq (Common.pos_of_one_le hn) (kernel_balance hp r c)

#print axioms kernel_balance
#print axioms coincidence_count
#print axioms equal_kernels

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
