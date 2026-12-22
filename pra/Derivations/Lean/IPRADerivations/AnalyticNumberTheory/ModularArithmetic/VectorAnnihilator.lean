import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorEquation

/-! For q = t p the kernel of scaling by t consists of multiples of p.
The solution is the same coordinate program as for a supplied witness. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p t : PTm n}

theorem solve_of_annihilator (B : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hp : Γ ⊢[PRAAx] le one p)
    (split : Γ ⊢[PRAAx] q ≐ t*p) (zeroed : Γ ⊢[PRAAx] rem (t*B) q ≐ zero) :
    Γ ⊢[PRAAx] rem (p * solve q p B) q ≐ rem B q := by
  have hq := le_congr (.eqRefl _) split.eqSymm (Common.one_le_mul _ _ ht hp)
  have prod := factor_of_dvd (d := q) (x := t*B) zeroed
  have eq := Common.mul_cancel_eq (Common.pos_of_one_le ht)
    (prod.eqTrans ((congrMul split (.eqRefl _)).eqTrans (mul_assoc _ _ _)))
  exact solve_of_witness _ _ _ _ hq hp (rem_of_eq eq.eqSymm)

theorem solve_annihilated_vector (D B : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hp : Γ ⊢[PRAAx] le one p)
    (split : Γ ⊢[PRAAx] q ≐ t*p)
    (zeroed : Γ ⊢[PRAAx] scalarVector q D t B ≐ scalarVector q D zero B) :
    Γ ⊢[PRAAx] scalarVector q D p (solveVector q D p B) ≐ scalarVector q D one B := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [ht,hp,split,zeroed] using [subst_scalarVector,subst_solveVector]
  have z := scalar_comparison_at hl zeroed
  ipra_rw [zero_mul,rem_zero] at z
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_
    (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  ipra_rw [solve_vector_at _ _ _ _ _ hl,one_mul]
  exact solve_of_annihilator _ ht hp split z

#print axioms solve_of_annihilator
#print axioms solve_annihilated_vector

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
