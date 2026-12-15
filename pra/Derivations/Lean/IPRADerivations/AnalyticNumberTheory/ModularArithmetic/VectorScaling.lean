import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith

/-! # Entrywise scalar multiplication modulo a positive integer

Input coordinates need no size bounds. Only the specified length is read. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_mul_congr rem_eq_of_eq_rem)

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

/-- Scalar multiplication composes at the same packet precision. -/
theorem scalar_vector_multiply (q D a b A : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarVector q D a (scalarVector q D b A) ≐ scalarVector q D (a*b) A := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_scalarVector]
  have pos := Common.pos_of_one_le hq
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_
    (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  exact (rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos (scalar_vector_at _ _ _ _ _ hl))).eqTrans
    (congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl _))

theorem scalar_residue_congr (q F a b A : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (e : Γ ⊢[PRAAx] rem a q ≐ rem b q) :
    Γ ⊢[PRAAx] scalarVector q F a A ≐ scalarVector q F b A := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,e] using [subst_scalarVector]
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_
    (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  exact rem_mul_congr (Common.pos_of_one_le hq) e (.eqRefl _)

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
