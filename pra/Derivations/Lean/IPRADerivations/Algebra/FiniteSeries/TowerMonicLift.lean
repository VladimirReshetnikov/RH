import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicLiftAgreement
import IPRADerivations.Algebra.FiniteSeries.TowerPrescribedPoly

/-! # Identifying the tower's unramified base relation

Changing the radix leaves the whole prescribed monic sequence unchanged.
Thus the relation used to lift roots is the coefficient word used by
multiplication matrices at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
  (residueRelation residue_relation_eq_lift residue_relation_eq_prescribed)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation subst_generatorRelation)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordLift
  (liftMonicWord subst_liftMonicWord lift_monic_word_lt lift_monic_word_digit_at prescribedMonicWord)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This also covers a prefix ending before the leading one. -/
theorem monic_word_seq_lift (p q d W N : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] monicWordSeq p d W N ≐ monicWordSeq q d (liftMonicWord p q d W) N := by
  refine packed_vectors_eq_of_entries N _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hp,hpq] using [subst_entry,subst_monicWordSeq,subst_liftMonicWord]
  ipra_scope i sh Δ shifting [p,q,d,W,N]
  let J := liftMonicWord p' q' d' W'
  ipra_cases (lt_or_le i d') as [low,high] with [hp,hpq,hi]
  · exact (monic_word_seq_low p' d' W' N' i hi low).eqTrans
      ((lift_monic_word_digit_at p' q' d' W' i hp hpq low).eqSymm.eqTrans
        (monic_word_seq_low q' d' J N' i hi low).eqSymm)
  ipra_cases (lt_or_eq_of_le high) as [above,top] with [hi]
  · exact (monic_word_seq_high p' d' W' N' i hi above).eqTrans
      (monic_word_seq_high q' d' J N' i hi above).eqSymm
  have hd := lt_congr top.eqSymm (.eqRefl _) hi
  exact (entry_congr (.eqRefl _) top.eqSymm).eqTrans
    ((monic_word_seq_top p' d' W' N' hd).eqTrans
      ((monic_word_seq_top q' d' J N' hd).eqSymm.eqTrans (entry_congr (.eqRefl _) top)))

/-- Read the generator relation over the larger base from the original
coefficient sequence. The input word can have unused high digits. -/
theorem monic_word_seq_residue_relation (p q d W N : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hpq : Γ ⊢[PRAAx] le p q) (hd : Γ ⊢[PRAAx] lt d N) :
    Γ ⊢[PRAAx] generatorRelation q d (residueVector q d (monicWordSeq p d W N)) ≐
      residueRelation p q d W := by
  have hq := le_trans hp hpq
  refine Prf.eqTrans ?_ (residue_relation_eq_lift p q d W hq).eqSymm
  unfold residueVector
  ipra_rw [monic_word_seq_lift p q d W N hp hpq] using [subst_generatorRelation,subst_scalarVector]
  exact monic_word_seq_generator_relation q d _ N hq hd (lift_monic_word_lt p q d W hq)

theorem prescribed_monic_word_generator_relation (p k d N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] lt d N) :
    Γ ⊢[PRAAx] generatorRelation (pw p k) d (residueVector (pw p k) d
      (monicWordSeq p d (firstMonicIrreducibleWord p d) N)) ≐ prescribedMonicWord p k d :=
  (monic_word_seq_residue_relation p _ d _ N hp (le_base_pw hk) hd).eqTrans
    (residue_relation_eq_prescribed p k d hp)

#print axioms monic_word_seq_lift
#print axioms monic_word_seq_residue_relation
#print axioms prescribed_monic_word_generator_relation

end LeanProofs.IPRA.Algebra.FiniteSeries
