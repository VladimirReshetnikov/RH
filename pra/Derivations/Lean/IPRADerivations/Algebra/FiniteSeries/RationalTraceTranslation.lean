import IPRADerivations.Algebra.FiniteSeries.RationalPhaseOrbit

/-! # Translation invariance of the normalized cyclic trace

Adding the same rational number to all m coordinates changes the
evaluation at one by m times that number. This is exactly the change
in m times the constant coefficient. The statement allows arbitrary
rational codes as inputs and uses only the live coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add multiply subst_add)
open RationalAlgebra (add_congr multiply_congr negative_congr multiply_commutative
  multiply_add add_shuffle negative_add)
open RationalDivision (multiply_recode_left subtract_self add_zero_right)
open RationalSumConstants (sum_constant term_constant)
open RationalSumAdditivity (added_term sum_additive)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translatedEntries (m A B z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    entry (Syn.shift A) (var 0) ≐ add (entry (Syn.shift B) (var 0)) (Syn.shift z))
ipra_subst translatedEntries [subst_entry,subst_add,Syn.subst_shift,Syn.shift_subst]

theorem translated_at_one (m A B z : PTm n) (wf : Γ ⊢[PRAAx] RationalNormalForm.wellFormed z)
    (h : Γ ⊢[PRAAx] translatedEntries m A B z) :
    Γ ⊢[PRAAx] rationalAtOne A m ≐ add (rationalAtOne B m) (multiply z (natCode m)) := by
  refine Prf.eqTrans ?_ (add_congr (.eqRefl _) (sum_constant m z wf))
  refine Prf.eqTrans ?_ (sum_additive (entry (var 1) (var 0)) RationalSumConstants.constantBody m B z)
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  refine Prf.eqTrans ?_ (added_term _ _ _ _ _).eqSymm
  rw [term_constant]
  simp only [RationalFiniteSum.term,inst2,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact h.allOpen.wk.impE hi

theorem translated_trace (s A B z : PTm n) (wf : Γ ⊢[PRAAx] RationalNormalForm.wellFormed z)
    (h : Γ ⊢[PRAAx] translatedEntries (succ s) A B z) :
    Γ ⊢[PRAAx] rationalTrace A s ≐ rationalTrace B s := by
  have head : Γ ⊢[PRAAx] entry A zero ≐ add (entry B zero) z := by
    have hz : Γ ⊢[PRAAx] lt zero (succ s) := Common.one_le_succ s
    unfold translatedEntries at h
    ipra_elim h at zero with [hz] using [subst_entry,subst_add]
  have extra := (multiply_commutative (Γ := Γ) (entry A zero) (natCode (succ s))).eqTrans
    ((multiply_congr (.eqRefl _) head).eqTrans ((multiply_add _ _ _).eqTrans
      (add_congr (multiply_commutative _ _) (multiply_commutative _ _))))
  have rest := (negative_congr (translated_at_one _ _ _ _ wf h)).eqTrans (negative_add _ _)
  unfold rationalTrace RationalNaturalFractions.unitWeight
  refine (multiply_congr ?_ (.eqRefl _)).eqTrans (multiply_recode_left _ _)
  exact (add_congr extra rest).eqTrans ((add_shuffle _ _ _ _).eqTrans
    ((add_congr (.eqRefl _) (subtract_self _)).eqTrans (add_zero_right _)))

#print axioms translated_at_one
#print axioms translated_trace

end LeanProofs.IPRA.Algebra.FiniteSeries
