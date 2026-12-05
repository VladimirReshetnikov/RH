import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCoefficientPrefixAction
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# The cumulative coefficient witness acts as the original carrying prefix

The action invariant is a bounded matrix-coordinate comparison. Its
successor uses associativity of the same packed residue multiplication.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefixCorrectness

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthCoefficientPrefix (carryCoefficientPrefix subst_carryCoefficientPrefix)
open HeckeColengthCoefficientPrefixAction (monic_coefficient_prefix_zero_action_at monic_coefficient_prefix_successor_action_at)
open HeckeColengthColumnPrefix (carryColumnPrefix subst_carryColumnPrefix)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width order selectedMinor)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices subst_equalResidueMatrices)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct subst_residueMatrixProduct)
open HeckeColengthResidueMatrixRelation (shiftThree matrixEntryContext matrix_entry_hyp matrix_entry_row_bound
  matrix_entry_column_bound matrix_entry_digit_bound equal_residue_matrices_intro residueMatrixEqualitySyntax residue_matrix_equality_syntax)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedPivot (selected_minor_source_column_reduced)

set_option autoImplicit false
set_option maxHeartbeats 740000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def prefixAction (P C A p E m N : PTm k) : Fm PTm k :=
  le N m ⟶ equalResidueMatrices (modulus P) (width P) m
    (residueMatrixProduct P C (carryCoefficientPrefix P C A p E m N) A m) (carryColumnPrefix P C A p E m N)

ipra_subst prefixAction [Fm.subst_imp, subst_le, subst_equalResidueMatrices, subst_residueMatrixProduct,
  subst_carryCoefficientPrefix, subst_carryColumnPrefix, modulus, width, subst_fstT, subst_sndT]

private def prefixActionSyntax (P C A p E m N : PTm k) : BFm k :=
  .imp (.le N m) (residueMatrixEqualitySyntax (modulus P) (width P) m
    (residueMatrixProduct P C (carryCoefficientPrefix P C A p E m N) A m) (carryColumnPrefix P C A p E m N))

private theorem prefix_action_syntax (P C A p E m N : PTm k) :
    formula (prefixActionSyntax P C A p E m N) = prefixAction P C A p E m N := rfl

private theorem initial_action (q D F S A p E m : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] prefixAction P C A p E m zero := by
  dsimp only
  have hq' := hq.shift.shift.shift; have hD' := hD.shift.shift.shift; have hF' := hF.shift.shift.shift
  refine .impI (.allI (.impI (.allI (.impI (.allI (.impI ?_))))))
  simp [Fm.shift, Syn.shift] at hq' hD' hF' ⊢
  exact rem_eq_of_eq_rem
    (Common.pos_of_one_le (raw_packet_modulus_positive _ _ _ _ (le_trans le_one_two hq'.wk.wk.wk.wk)))
    (monic_coefficient_prefix_zero_action_at _ _ _ _ _ _ _ _ _ _ _
      hq'.wk.wk.wk.wk hD'.wk.wk.wk.wk hF'.wk.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp1 Prf.hyp0)

private theorem advance_action (p D S A E m H N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] prefixAction P C A p E m N) →
    (Γ ⊢[PRAAx] prefixAction P C A p E m (succ N)) := by
  dsimp only; intro first previous
  have hpc' := hpc.shift.shift.shift; have hD' := hD.shift.shift.shift
  have found' := found.shift.shift.shift; have first' := first.shift.shift.shift
  have old := (previous.wk.impE (le_trans (le_succ_self N) (Prf.hyp0 : le (succ N) m :: Γ ⊢[PRAAx] _))).shift.shift.shift
  refine .impI (.allI (.impI (.allI (.impI (.allI (.impI ?_))))))
  simp [Fm.shift, Syn.shift] at hpc' hD' found' first' old ⊢
  exact congrAp2 remF
    (monic_coefficient_prefix_successor_action_at _ _ _ _ _ _ _ _ _ _ _
      hpc'.wk.wk.wk.wk hD'.wk.wk.wk.wk found'.wk.wk.wk.wk Prf.hyp0.wk.wk.wk
      Prf.hyp0.wk.wk Prf.hyp1 first'.wk.wk.wk.wk old.wk.wk.wk Prf.hyp0)
    (.eqRefl _)

/-- The cumulative coefficient matrix acts on the given original residue
matrix as the actual computed carrying prefix. -/
theorem monic_coefficient_prefix_action (p D S A E m H N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N m) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let K := carryCoefficientPrefix P C A p E m N
    let X := carryColumnPrefix P C A p E m N
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) m (residueMatrixProduct P C K A m) X) := by
  intro q C P K X first
  have kept : Γ ⊢[PRAAx] prefixAction P C A p E m N := by
    have upto := induction_at (Γ := Γ)
      (prefixActionSyntax (Syn.shift P) (Syn.shift C) (Syn.shift A) (Syn.shift p)
        (Syn.shift E) (Syn.shift m) (var 0)) N
      (by
        simp only [prefix_action_syntax, subst_prefixAction, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        have hq : Γ ⊢[PRAAx] le two q := le_trans (prime_of_test hpc).andE₁
          (le_base_pw (Order.lt_succ_of_le (zero_le H)))
        exact initial_action q D (prescribedMonicWord p (succ H) D) S A p E m hq hD
          (lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)))
      (by
        have hpc' := hpc.shift; have hD' := hD.shift; have found' := found.shift; have first' := first.shift
        simp only [prefix_action_syntax, subst_prefixAction, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        simp [Fm.shift, Syn.shift, P, C, q] at hpc' hD' found' first' ⊢
        exact advance_action _ _ _ _ _ _ _ _ hpc'.wk hD'.wk found'.wk first'.wk Prf.hyp0)
    simpa only [prefix_action_syntax, subst_prefixAction, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using upto
  exact kept.impE hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefixCorrectness
