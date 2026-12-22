import IPRADerivations.Foundations.SequenceEntries

/-! # Entrywise scalar multiplication of residue vectors

Input coordinates need no size bounds. Only the specified length is read.
The coordinate equations below work even at modulus zero. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def scalarVectorBody : PTm 2 :=
  rem (fstT (sndT (var 1)) * entry (sndT (sndT (var 1))) (var 0)) (fstT (var 1))

/-- Reduce a scalar multiple of every coordinate in the same basis. -/
def scalarVector (q D a B : PTm k) : PTm k := sequence scalarVectorBody D (pairT q (pairT a B))

ipra_subst scalarVector [subst_sequence, subst_pairT]

theorem scalar_vector_at (q D a B l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (scalarVector q D a B) l ≐ rem (a * entry B l) q := by
  refine (sequence_decode scalarVectorBody hl).eqTrans ?_
  simp only [scalarVectorBody, inst2, rem, subst_ap2, PTm.subst_mul, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have ab := snd_pair (Γ := Γ) q (pairT a B)
  exact congrAp2 remF (congrMul ab.fstE (entry_congr ab.sndE (.eqRefl l))) (fst_pair q (pairT a B))

/-- Read a packed scalar equation as a congruence on any coordinate. -/
theorem scalar_solution_at {q D c A B i : PTm k}
    (hi : Γ ⊢[PRAAx] lt i D) (eq : Γ ⊢[PRAAx] scalarVector q D c A ≐ B) :
    Γ ⊢[PRAAx] rem (c * entry A i) q ≐ rem (entry B i) q :=
  (rem_rem_of_dvd (dvd_refl q)).eqSymm.eqTrans
    (rem_of_eq ((scalar_vector_at q D c A i hi).eqSymm.eqTrans (entry_congr eq (.eqRefl i))))

/-- When both sides are scaled, read their reduced entries directly. -/
theorem scalar_comparison_at {q D a b A B i : PTm k}
    (hi : Γ ⊢[PRAAx] lt i D)
    (eq : Γ ⊢[PRAAx] scalarVector q D a A ≐ scalarVector q D b B) :
    Γ ⊢[PRAAx] rem (a * entry A i) q ≐ rem (b * entry B i) q :=
  (scalar_vector_at q D a A i hi).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl i)).eqTrans (scalar_vector_at q D b B i hi))

/-- Scalar multiplication composes at the same packet precision. -/
theorem scalar_vector_multiply (q D a b A : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarVector q D a (scalarVector q D b A) ≐ scalarVector q D (a*b) A := by
  let _ := hq
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_scalarVector]
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_
    (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  exact (Division.rem_mul_congr_all (.eqRefl _) (scalar_solution_at hl (.eqRefl _)).eqSymm).eqTrans
    (rem_of_eq (mul_assoc _ _ _).eqSymm)

theorem scalar_residue_congr (q F a b A : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (e : Γ ⊢[PRAAx] rem a q ≐ rem b q) :
    Γ ⊢[PRAAx] scalarVector q F a A ≐ scalarVector q F b A := by
  let _ := hq
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [e] using [subst_scalarVector]
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_
    (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  exact Division.rem_mul_congr_all e (.eqRefl _)

theorem scalar_product_congr (q F a b c d A : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (e : Γ ⊢[PRAAx] rem (a*b) q ≐ rem (c*d) q) :
    Γ ⊢[PRAAx] scalarVector q F a (scalarVector q F b A) ≐
      scalarVector q F c (scalarVector q F d A) :=
  (scalar_vector_multiply _ _ _ _ _ hq).eqTrans
    ((scalar_residue_congr _ _ _ _ _ hq e).eqTrans (scalar_vector_multiply _ _ _ _ _ hq).eqSymm)

#print axioms scalar_vector_at
#print axioms scalar_vector_multiply
#print axioms scalar_residue_congr
#print axioms scalar_product_congr

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
