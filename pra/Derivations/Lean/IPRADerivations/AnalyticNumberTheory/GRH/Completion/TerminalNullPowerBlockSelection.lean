import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockSum

/-! Recover the last coordinate of every powered coupling from both
computed tables. The index in the grade array and the value array
is the same, including for an exponent of one. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalRepresentations (represents_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open TerminalJetExponential (divisor subst_divisor divisor_positive)
open ValuationMul (not_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def picked (p J X j : PTm n) :=
  entry (entry X j) (pred (pw p (entry J j)))
ipra_subst picked

theorem grade_table_length (p V T i : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] sndT (entry (gradeTable p V T) i) ≐ powerLength (entry V i) :=
  (congrSnd (grade_table_at p V T i hi)).eqTrans (snd_pair _ _)

theorem picked_grade (p V T i j : PTm n) (hi : Γ ⊢[PRAAx] lt i T)
    (hj : Γ ⊢[PRAAx] lt j (powerLength (entry V i))) :
    Γ ⊢[PRAAx] entry (fstT (entry (gradeTable p V T) i)) j ≐
      picked p (powerIndices (entry V i)) (powerGrades (entry V i)) j := by
  refine (entry_congr ((congrFst (grade_table_at _ _ _ _ hi)).eqTrans (fst_pair _ _)) (.eqRefl _)).eqTrans ?_
  exact block_last_at _ _ _ _ _ hj

theorem picked_value (p W D V T i j : PTm n) (hi : Γ ⊢[PRAAx] lt i T)
    (hj : Γ ⊢[PRAAx] lt j (powerLength (entry V i))) :
    Γ ⊢[PRAAx] entry (sndT (entry (selectedTable p W D V T) i)) j ≐
      picked p (powerIndices (entry V i)) (powerValues (entry V i)) j := by
  refine (entry_congr ((congrSnd (selected_table_at _ _ _ _ _ _ hi)).eqTrans (snd_pair _ _)) (.eqRefl _)).eqTrans ?_
  exact block_last_at _ _ _ _ _ hj

theorem picked_integral (p W D V T i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i T)
    (hw : Γ ⊢[PRAAx] integral p (powerScalar (entry V i))) :
    Γ ⊢[PRAAx] integral p (fstT (entry (selectedTable p W D V T) i)) := by
  have eq : Γ ⊢[PRAAx] fstT (entry (selectedTable p W D V T) i) ≐ selectedWeight p W D (entry V i) :=
    (congrFst (selected_table_at _ _ _ _ _ _ hi)).eqTrans (fst_pair _ _)
  ipra_rw [eq] using [subst_integral]
  exact power_weight_integral _ _ _ _ _ _ _ _ _ hp hw

#print axioms grade_table_length
#print axioms picked_grade
#print axioms picked_value
#print axioms picked_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
