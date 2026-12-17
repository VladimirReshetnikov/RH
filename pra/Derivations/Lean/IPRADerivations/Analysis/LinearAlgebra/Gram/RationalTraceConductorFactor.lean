import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePowerFactor

/-! # Specialize cyclic residue descent to the two conductor tables -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixValuation (reducedAt)
open RationalStarAlgebraTraceForm (stdCol)

namespace TraceOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : TraceOrder n} {p m s e : PTm n}

theorem unit_extend (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] A.valid)
    (b : Γ ⊢[PRAAx] B.valid) (unit : A.a = stdCol A.dim zero) (ub : Γ ⊢[PRAAx] B.unitBound p) :
    Γ ⊢[PRAAx] (A.tensor B).unitBound p :=
  unit_tensor hp (Common.one_le_mul A.dim B.dim a.andE₁ b.andE₁) (unit_standard hp a.andE₁ unit) ub

theorem degree_bound (hm : Γ ⊢[PRAAx] le two m) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] lt one (m*s) := by
  have step := Order.mul_lt_mul_right hs (show Γ ⊢[PRAAx] lt one m from hm)
  exact lt_of_le_of_lt hs (lt_congr (one_mul s) (.eqRefl _) step)

theorem cyclotomic_residues (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le two m)
    (size : Γ ⊢[PRAAx] p ≐ succ m) (hs : Γ ⊢[PRAAx] le one s)
    (b : Γ ⊢[PRAAx] B.valid) (ub : Γ ⊢[PRAAx] B.unitBound p)
    (red : Γ ⊢[PRAAx] reducedAt p B.E B.dim)
    (tests : Γ ⊢[PRAAx] (cyclotomic p m s).cycleTests p s) :
    Γ ⊢[PRAAx] (cyclotomic p m s).residues B p := by
  have a := cyclotomic_valid hs hp.andE₁ (size.eqTrans (succ_eq_add_one m))
  exact residues_of_cycle hp hs size (.eqRefl _) (degree_bound hm hs) a b rfl
    (RationalCyclotomic.basis_power hs (mul_comm m s)) ub red tests

theorem binary_residues (hp : Γ ⊢[PRAAx] prime two)
    (b : Γ ⊢[PRAAx] B.valid) (ub : Γ ⊢[PRAAx] B.unitBound two)
    (red : Γ ⊢[PRAAx] reducedAt two B.E B.dim)
    (tests : Γ ⊢[PRAAx] (binary e).cycleTests two (pw two (succ e))) :
    Γ ⊢[PRAAx] (binary e).residues B two := by
  have dim := pw_succ (Γ := Γ) two e
  have pos := degree_bound (Γ := Γ) (le_refl two) (pw_one_le Common.one_le_two e)
  have hh := lt_congr (.eqRefl _) ((mul_comm two (pw two e)).eqTrans dim.eqSymm) pos
  exact residues_of_cycle hp (pw_one_le Common.one_le_two (succ e)) (.eqRefl _)
    (one_mul _).eqSymm hh (binary_marked e).andE₁ b rfl (RationalNegacyclic.basis_power _) ub red tests

#print axioms unit_extend
#print axioms cyclotomic_residues
#print axioms binary_residues

end TraceOrder

end LeanProofs.IPRA.Analysis.RationalMetricGraph
