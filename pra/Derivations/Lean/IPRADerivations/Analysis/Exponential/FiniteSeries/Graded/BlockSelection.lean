import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.PowerTables

/-! Recover the last coordinate of every powered coupling from both
computed tables. The index in the grade array and the value array
is the same, including for an exponent of one. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.PowerBlocks
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalDeterminantPrimeIntegral (integral subst_integral)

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

end LeanProofs.IPRA.Analysis.GradedExponential
