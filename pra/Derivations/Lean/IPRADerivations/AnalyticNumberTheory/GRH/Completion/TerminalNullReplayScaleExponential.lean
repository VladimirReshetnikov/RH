import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionModel

/-! Prove integrality of the powered exponential expansion from the grade equations on the selected occurrences. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (scales)
open RationalDeterminantPrimeIntegral (integral integralTerms subst_integral integral_multiply integral_sum)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open private graded_eq_congr from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionModel

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_integral_at (p W D I C V T i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (hI : Γ ⊢[PRAAx] le I D) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hi : Γ ⊢[PRAAx] lt i T) (hw : Γ ⊢[PRAAx] integral p (powerScalar (entry V i)))
    (grades : Γ ⊢[PRAAx] gradedList p W D I (fstT (entry (gradeTable p V T) i))
      (sndT (entry (selectedTable p W D V T) i)) (sndT (entry (gradeTable p V T) i))) :
    Γ ⊢[PRAAx] integral p (inst2 powerBody i (powerData p W D V)) := by
  refine integral_congr _ ((power_term_at p W D V T i hp hW hs.andE₁ hi).eqTrans
    (expansion_body_at _ _ _ _ _ _)) ?_
  exact integral_multiply _ _ _ hp (picked_integral p W D V T i hp hi hw)
    (graded_exponential_integral _ _ _ _ _ _ _ _ hp hW hs hI grades)

variable {M : PRAModel} {x : M.V}

theorem selected_graded_list (g : Generated M x) (p W D I V T i : PTm 1)
    (hi : lt i T ∈ theory M x)
    (factors : ∀ j : PTm 1, lt j (powerLength (entry V i)) ∈ theory M x →
      let v := entry V i
      gradedEquations p W D I (picked p (powerIndices v) (powerGrades v) j)
        (picked p (powerIndices v) (powerValues v) j) ∈ theory M x) :
    gradedList p W D I (fstT (entry (gradeTable p V T) i))
      (sndT (entry (selectedTable p W D V T) i)) (sndT (entry (gradeTable p V T) i)) ∈ theory M x := by
  unfold gradedList
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_gradedEquations,subst_entry,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero]
  intro j hj
  change lt j (sndT (entry (gradeTable p V T) i)) ∈ theory M x at hj
  have nil : Uses (theory M x) [] := by simp [Uses]
  have u := prepend hi (prepend hj nil)
  have hit := close (maximal M x) u (lt_congr (.eqRefl j)
    (grade_table_length p V T i (item u 0)) (item u 1))
  have ctx := prepend hi (prepend hit (prepend (factors j hit) nil))
  exact close (maximal M x) ctx (graded_eq_congr
    (picked_grade p V T i j (item ctx 0) (item ctx 1))
    (picked_value p W D V T i j (item ctx 0) (item ctx 1)) (item ctx 2))

theorem power_sum_integral (g : Generated M x) (p W D I C V T : PTm 1)
    (hp : prime p ∈ theory M x) (hW : le one W ∈ theory M x)
    (hI : le I D ∈ theory M x) (hs : scales p D I C ∈ theory M x)
    (rows : ∀ i : PTm 1, lt i T ∈ theory M x →
      let v := entry V i
      integral p (powerScalar v) ∈ theory M x ∧
      ∀ j : PTm 1, lt j (powerLength v) ∈ theory M x →
        gradedEquations p W D I (picked p (powerIndices v) (powerGrades v) j)
          (picked p (powerIndices v) (powerValues v) j) ∈ theory M x) :
    integral p (powerSum p W D V T) ∈ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have terms : integralTerms powerBody p (powerData p W D V) T ∈ theory M x := by
    unfold integralTerms
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_integral,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    intro i hi
    change lt i T ∈ theory M x at hi
    obtain ⟨hw,factors⟩ := rows i hi
    have grades := selected_graded_list g p W D I V T i hi factors
    have tail := prepend hi (prepend hw (prepend grades nil))
    have ctx := prepend hp (prepend hW (prepend hI (prepend hs tail)))
    exact close (maximal M x) ctx (power_integral_at p W D I C V T i
      (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5) (item ctx 6))
  have ctx := prepend hp (prepend terms nil)
  exact close (maximal M x) ctx (integral_sum _ _ _ _ (item ctx 0) (item ctx 1))

#print axioms power_integral_at
#print axioms selected_graded_list
#print axioms power_sum_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
