import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotIdentity

/-! An integral coefficient row acts on a vector of residue weights. Reading the column at the last surviving pivot eliminates all other terms before taking the final remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open SourceCoefficientReductionSignedScalar (signed_one signed_zero)
open SourceCoefficientReductionIntegerReading (integerPos integerNeg subst_integerPos subst_integerNeg
  integer_parts_of_reading)
open SourceCoefficientReductionCertificate (pivotIdentity subst_pivotIdentity pivot_identity_at)
open SourceCoefficientReductionTriangularIdentity (pivotsBelow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem isolate_term (f : PTm 2) (N i x : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (other : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ inst2 f i x := by
  refine (sum_congr_bounded f (dB f) x (pairT i x) N ?_).eqTrans (sum_delta f hi)
  ipra_enter [hj]
  rw [inst2_dB]
  ipra_rw [fst_pair,snd_pair] using [subst_eqb,subst_inst2]
  have h := other.allOpen.wk.impE hj
  ipra_cases (eq_or_ne (var 0) (Syn.shift i)) as [same,diff] with [h]
  · exact ((congrMul (eqb_of_eq same.eqSymm) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
  · exact (h.impE diff).eqTrans (mul_eq_zero_of_left (eqb_of_ne (Order.ne_symm diff))).eqSymm

def integerLift (q z : PTm n) := integerPos z + monus q one * integerNeg z
ipra_subst integerLift

def comboTerm (q A B j t : PTm n) :=
  rem (entry A t) q * integerLift q (cell B t j)
ipra_subst comboTerm

def comboBody : PTm 2 :=
  comboTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))) (var 0)

def comboData (q A B j : PTm n) := pairT q (pairT A (pairT B j))
ipra_subst comboData

def comboCoefficient (q A B N j : PTm n) := ap2 (sumF comboBody) N (comboData q A B j)
ipra_subst comboCoefficient

theorem combo_body_at (q A B j t : PTm n) :
    Γ ⊢[PRAAx] inst2 comboBody t (comboData q A B j) ≐ comboTerm q A B j t := by
  ipra_eval [comboBody,comboData,subst_comboTerm]

theorem pivot_term (q A B P N L s : PTm n)
    (h : Γ ⊢[PRAAx] pivotIdentity B P N L) (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] comboTerm q A B (entry P s) s ≐ rem (entry A s) q := by
  have read := (pivot_identity_at B P N L s s h hs hs (le_refl _)).eqTrans
    ((delta_equal s s (.eqRefl _)).eqTrans signed_one.eqSymm)
  have v := integer_parts_of_reading _ _ _ read
  unfold comboTerm integerLift
  ipra_rw [v.andE₁,v.andE₂,monus_zero,zero_monus]
  ipra_ring

theorem off_pivot (q A B P N L t : PTm n) (h : Γ ⊢[PRAAx] pivotIdentity B P N L)
    (hs : Γ ⊢[PRAAx] lt (lastResidue q A N) N) (ht : Γ ⊢[PRAAx] lt t N)
    (ne : Γ ⊢[PRAAx] neg (t ≐ lastResidue q A N)) :
    Γ ⊢[PRAAx] comboTerm q A B (entry P (lastResidue q A N)) t ≐ zero := by
  ipra_cases (lt_or_le (lastResidue q A N) t) as [late,early] with [h,hs,ht,ne]
  · exact mul_eq_zero_of_left (after_last_residue q A N t ht late)
  have read := (pivot_identity_at B P N L t _ h ht hs early).eqTrans
    ((delta_unequal _ _ ne).eqTrans signed_zero.eqSymm)
  have v := integer_parts_of_reading _ _ _ read
  unfold comboTerm integerLift
  ipra_rw [v.andE₁,v.andE₂,monus_zero]
  ipra_ring

theorem pivot_column (q A B P N L : PTm n) (h : Γ ⊢[PRAAx] pivotIdentity B P N L)
    (hs : Γ ⊢[PRAAx] lt (lastResidue q A N) N) :
    let s := lastResidue q A N
    Γ ⊢[PRAAx] comboCoefficient q A B N (entry P s) ≐ rem (entry A s) q := by
  intro s
  refine (isolate_term comboBody N s (comboData q A B (entry P s)) hs ?_).eqTrans
    ((combo_body_at q A B _ s).eqTrans (pivot_term _ _ _ _ _ _ _ h hs))
  dsimp only [s]
  ipra_enter [ht,ne] with [h,hs] using [subst_pivotIdentity,subst_lastResidue,subst_comboData]
  exact (combo_body_at _ _ _ _ _).eqTrans (off_pivot _ _ _ _ _ _ _ h hs ht ne)

#print axioms isolate_term
#print axioms combo_body_at
#print axioms pivot_term
#print axioms off_pivot
#print axioms pivot_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
