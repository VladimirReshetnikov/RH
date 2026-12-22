import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling
import IPRADerivations.DiophantineNumberTheory.LinearCongruenceCriteria
import IPRADerivations.DiophantineNumberTheory.LinearCongruenceScale

/-! # Divisibility tests and scaled congruences for residue vectors

A witness implies the test on any prefix. Conversely the test on the
full vector suffices for a normalized target. A scaled comparison
transports the test when the modulus contains the required factors. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A solution supplies all prefix tests, with no positivity assumptions. -/
theorem vector_necessary_all {q D c B Z I : PTm n}
    (hi : Γ ⊢[PRAAx] le I D) (eq : Γ ⊢[PRAAx] scalarVector q D c Z ≐ B) :
    Γ ⊢[PRAAx] vectorDivisible q I c B := by
  unfold vectorDivisible
  ipra_enter [hl] with [hi,eq] using [subst_scalarVector]
  exact congruence_necessary_all (scalar_solution_at (lt_of_lt_of_le hl hi) eq)

theorem vector_necessary (q D c B Z I : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c)
    (hi : Γ ⊢[PRAAx] le I D) (eq : Γ ⊢[PRAAx] scalarVector q D c Z ≐ B) :
    Γ ⊢[PRAAx] vectorDivisible q I c B :=
  let _ := hq
  let _ := hc
  vector_necessary_all hi eq

theorem vector_sufficient (q D c B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c)
    (red : Γ ⊢[PRAAx] scalarVector q D one B ≐ B)
    (div : Γ ⊢[PRAAx] vectorDivisible q D c B) :
    Γ ⊢[PRAAx] scalarVector q D c (solveVector q D c B) ≐ B := by
  refine Prf.eqTrans ?_ red
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hq,hc,div] using [subst_scalarVector,subst_solveVector,subst_vectorDivisible]
  refine (scalar_vector_at _ _ _ _ _ hi).eqTrans ?_
  exact (solve_vector_entry _ _ _ _ _ hq hc hi div).eqTrans (Prf.eqTrans
    (rem_of_eq (one_mul _).eqSymm) (scalar_vector_at _ _ _ _ _ hi).eqSymm)

theorem vector_divisible_of_scaled {q D b c t A B : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le b D)
    (reserve : Γ ⊢[PRAAx] dvd (gcd c q*t) q)
    (eq : Γ ⊢[PRAAx] scalarVector q D t A ≐ scalarVector q D t B)
    (div : Γ ⊢[PRAAx] vectorDivisible q b c A) :
    Γ ⊢[PRAAx] vectorDivisible q b c B := by
  unfold vectorDivisible
  let _ := hq
  let _ := hc
  ipra_enter [hi] with [ht,hb,eq,div,reserve] using
    [subst_scalarVector, subst_vectorDivisible, dvd, rem, ↓Gcd.subst_gcd]
  have step := scalar_comparison_at (lt_of_lt_of_le hi hb) eq
  exact (rem_of_scaled_all ht reserve step).eqSymm.eqTrans (vector_divisible_at div hi)

theorem packet_scale_gcd {q D t A B : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] le one t)
    (eq : Γ ⊢[PRAAx] scalarVector q D t A ≐ scalarVector q D t B) :
    Γ ⊢[PRAAx] scalarVector q D (gcd t q) A ≐ scalarVector q D (gcd t q) B := by
  let z := solve q t (gcd t q)
  have sol := (rem_of_eq (mul_comm z t)).eqTrans
    (solve_of_divisible q t (gcd t q) hq ht (dvd_refl _))
  have act (H : PTm n) := (scalar_vector_multiply q D z t H hq).eqTrans
    (scalar_residue_congr _ _ _ _ _ hq sol)
  have congrArgScale : Γ ⊢[PRAAx] scalarVector q D z (scalarVector q D t A) ≐
      scalarVector q D z (scalarVector q D t B) := by
    ipra_rw [eq] using [subst_scalarVector]
  exact (act A).eqSymm.eqTrans (congrArgScale.eqTrans (act B))

#print axioms vector_necessary
#print axioms vector_sufficient
#print axioms vector_divisible_of_scaled
#print axioms packet_scale_gcd

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
