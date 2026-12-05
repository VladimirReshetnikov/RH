import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularPrefixStep
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnDivisibility

/-! Keep the earlier Smith restrictions under the actual rectangular coefficient action. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularPrefixPreserve

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryDivisibility (monic_carry_dot_preserves_divisibility_at)
open HeckeColengthColumnDivisibility (divisible_source_column_cell_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at)
open HeckeColengthPivotSelection (choosePivot carryColumn)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix subst_rectangularCoefficientPrefix
  monic_rectangular_prefix_pivot_live)
open HeckeColengthRectangularPrefixStep (monic_rectangular_prefix_next_product_at monic_rectangular_prefix_step_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A previously established prime-power restriction still holds
after the literal next rectangular coefficient update. -/
theorem monic_rectangular_prefix_preserves_at (p D S A E n r H c j i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hi : Γ ⊢[PRAAx] lt i n) (hc : Γ ⊢[PRAAx] lt c r) (hj : Γ ⊢[PRAAx] lt j r)
    (he : Γ ⊢[PRAAx] le (entry E j) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let K := rectangularCoefficientPrefix P C A p E n r c
    let L := rectangularCoefficientPrefix P C A p E n r (succ c)
    let B := residueMatrixProductRect P C K A n r
    let b := pw p (entry E j)
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) b (sourceColumn B n j) n) →
    (Γ ⊢[PRAAx] rem (entry (cell (residueMatrixProductRect P C L A n r) i j) l) b ≐ zero) := by
  intro q C P K L B b hl old
  let F := prescribedMonicWord p (succ H) D
  let a := pw p (entry E c)
  let M := carryColumn P C B a n c
  let t := pw p (monus (succ H) (entry E j))
  let pivot := choosePivot P C (sourceColumn B n c) n
  have hp := (prime_of_test hpc).andE₁
  have hq := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have positive := pw_one_le (le_trans le_one_two hp) (entry E j)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have precise : Γ ⊢[PRAAx] modulus P ≐ b*t :=
    fields.andE₁.eqTrans ((congrAp2 powF (eq_add_of_le he) (.eqRefl p)).eqTrans (pw_add _ _ _))
  have hn : Γ ⊢[PRAAx] le one n := le_trans (Order.succ_le_succ (zero_le i)) hi
  have live := monic_rectangular_prefix_pivot_live p D S A E n r H c hpc hD found hn hc
  have row := divisible_source_column_cell_at (modulus P) (width P) b B n j i hi old
  have pivotRow := divisible_source_column_cell_at (modulus P) (width P) b B n j pivot live old
  have kept := monic_carry_dot_preserves_divisibility_at q D F S B B a n c i j l b t
    hq hD fit hi positive precise live hl row pivotRow
  have action := monic_rectangular_prefix_next_product_at q D F S A p E n r c i j l hq hD fit hi hj hl
  have read := residue_matrix_product_rect_at P C M B n r i j l hi hj hl
  exact (congrAp2 remF (action.eqTrans read) (.eqRefl b)).eqTrans kept

/-- At a live projection coordinate, the next actual prefix either
establishes its own restriction or preserves the earlier one. -/
theorem monic_rectangular_prefix_column_advance (p D S A E n r H c j : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hc : Γ ⊢[PRAAx] lt c r) (hj : Γ ⊢[PRAAx] lt j r) (he : Γ ⊢[PRAAx] le (entry E j) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let B := residueMatrixProductRect P C (rectangularCoefficientPrefix P C A p E n r c) A n r
    let L := residueMatrixProductRect P C (rectangularCoefficientPrefix P C A p E n r (succ c)) A n r
    let b := pw p (entry E j)
    (Γ ⊢[PRAAx] c ≐ j ⋎ divisibleSourceColumn (modulus P) (width P) b (sourceColumn B n j) n) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) b (sourceColumn L n j) n) := by
  dsimp only; intro previous
  have hpc' := hpc.shift.shift; have hD' := hD.shift.shift; have found' := found.shift.shift
  have hc' := hc.shift.shift; have hj' := hj.shift.shift; have he' := he.shift.shift
  have prior := previous.shift.shift
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift] at hpc' hD' found' hc' hj' he' prior ⊢
  exact .andI
    (lt_congr ((entry_congr (source_column_at _ _ _ _ Prf.hyp1) (.eqRefl (var 0))).eqTrans
      (residue_matrix_product_rect_at _ _ _ _ _ _ _ _ _ Prf.hyp1 hj'.wk.wk Prf.hyp0)).eqSymm
        (.eqRefl _) ((div_mod_at (Common.pos_of_one_le
          (le_congr (.eqRefl one) (raw_packet_tensor_unit_fields _ _ _ _).andE₁.eqSymm
            (pw_one_le (le_trans le_one_two (prime_of_test hpc'.wk.wk).andE₁) _)))).andE₂))
    ((congrAp2 remF (entry_congr (source_column_at _ _ _ _ Prf.hyp1) (.eqRefl (var 0))) (.eqRefl _)).eqTrans
      (.orE prior.wk.wk
        ((congrAp2 remF (entry_congr (entry_congr (entry_congr (.eqRefl _) (.eqRefl _)) Prf.hyp0) (.eqRefl _))
          (congrAp2 powF (entry_congr (.eqRefl _) Prf.hyp0) (.eqRefl _))).eqSymm.eqTrans
            (monic_rectangular_prefix_step_at _ _ _ _ _ _ _ _ _ _ _
              hpc'.wk.wk.wk hD'.wk.wk.wk found'.wk.wk.wk Prf.hyp1.wk hc'.wk.wk.wk
              (le_congr (entry_congr (.eqRefl _) Prf.hyp0).eqSymm (.eqRefl _) he'.wk.wk.wk)
              Prf.hyp0.wk).andE₁)
        (monic_rectangular_prefix_preserves_at _ _ _ _ _ _ _ _ _ _ _ _
          hpc'.wk.wk.wk hD'.wk.wk.wk found'.wk.wk.wk Prf.hyp1.wk hc'.wk.wk.wk hj'.wk.wk.wk he'.wk.wk.wk
          Prf.hyp0.wk Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularPrefixPreserve
