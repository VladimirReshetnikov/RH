import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerGcdProduct
import IPRADerivations.DiophantineNumberTheory.LinearCongruenceCriteria
import IPRADerivations.DiophantineNumberTheory.LinearCongruenceScale
import IPRADerivations.Core.LogicTactics

/-! # Divisibility tests and scaled congruences for residue vectors

A witness implies the test on any prefix. Conversely the test on the
full vector suffices for a normalized target. A scaled comparison
transports the test when the modulus contains the required factors. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_eq_of_eq_rem)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem vector_necessary (q D c B Z I : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c)
    (hi : Γ ⊢[PRAAx] le I D) (eq : Γ ⊢[PRAAx] scalarVector q D c Z ≐ B) :
    Γ ⊢[PRAAx] vectorDivisible q I c B := by
  unfold vectorDivisible
  ipra_enter [hl] with [hq,hc,hi,eq] using [subst_scalarVector]
  ipra_scope l sh Δ
  have read := (entry_congr eq.eqSymm (.eqRefl l)).eqTrans
    (scalar_vector_at _ _ _ _ _ (lt_of_lt_of_le hl hi))
  have pos := Common.pos_of_one_le hq
  exact congruence_necessary (Common.pos_of_one_le hc) pos (rem_eq_of_eq_rem pos read).eqSymm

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
    (congrAp2 remF (one_mul _).eqSymm (.eqRefl _)) (scalar_vector_at _ _ _ _ _ hi).eqSymm)

private theorem subst_reserve {m : ℕ} (σ : Fin n → PTm m) (q c t : PTm n) :
    (dvd (gcd c q*t) q).subst σ =
      dvd (gcd (Syn.subst σ c) (Syn.subst σ q)*Syn.subst σ t) (Syn.subst σ q) := by
  simp only [dvd,Fm.subst_eq,rem,subst_ap2,PTm.subst_mul,gcd,subst_ex2,PTm.subst_succ,PTm.subst_zero]

theorem vector_divisible_of_scaled {q D b c t A B : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le b D)
    (reserve : Γ ⊢[PRAAx] dvd (gcd c q*t) q)
    (eq : Γ ⊢[PRAAx] scalarVector q D t A ≐ scalarVector q D t B)
    (div : Γ ⊢[PRAAx] vectorDivisible q b c A) :
    Γ ⊢[PRAAx] vectorDivisible q b c B := by
  unfold vectorDivisible
  ipra_enter [hi] with [hq,hc,ht,hb,eq,div] using [subst_entry,
    subst_scalarVector,subst_vectorDivisible]
  ipra_scope i sh Δ shifting [q,D,c,t,A,B]
  have bound := lt_of_lt_of_le hi hb
  have atRow := (scalar_vector_at q' D' t' A' i bound).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl _)).eqTrans (scalar_vector_at _ _ _ _ _ bound))
  have pos := Common.one_le_of_pos (gcd_pos (B := q') (Common.pos_of_one_le hc))
  have res := reserve.shift
  simp only [Fm.shift,subst_reserve] at res
  exact dvd_of_scaled hq pos ht res.wk atRow (vector_divisible_at div hi)

theorem packet_scale_gcd {q D t A B : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] le one t)
    (eq : Γ ⊢[PRAAx] scalarVector q D t A ≐ scalarVector q D t B) :
    Γ ⊢[PRAAx] scalarVector q D (gcd t q) A ≐ scalarVector q D (gcd t q) B := by
  let z := solve q t (gcd t q)
  have div := dvd_self' (gcd_pos (B := q) (Common.pos_of_one_le ht))
  have sol := (congrAp2 remF (mul_comm z t) (.eqRefl q)).eqTrans
    (solve_of_divisible q t _ hq ht div)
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
