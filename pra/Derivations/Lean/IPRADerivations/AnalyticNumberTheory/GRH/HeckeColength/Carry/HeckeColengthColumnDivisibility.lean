import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryDivisibility

/-!
# Keep a full original column divisible through the computed carry
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnDivisibility

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryDivisibility (monic_scaled_carry_preserves_divisibility_at)
open HeckeColengthCarryScale (scaledCarryTable subst_scaledCarryTable scaled_carry_coordinate_reduced)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthNormalizedColumn
  (divisibleResidueRow subst_divisibleResidueRow divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Extract the divisibility formula on the actual packed matrix cell. -/
theorem divisible_source_column_cell_at (q D b A m j i : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m)
    (known : Γ ⊢[PRAAx] divisibleSourceColumn q D b (sourceColumn A m j) m) :
    Γ ⊢[PRAAx] divisibleResidueRow q D b (cell A i j) := by
  let Z := sourceColumn A m j
  have row : Γ ⊢[PRAAx] lt i m ⟶ divisibleResidueRow q D b (entry Z i) := by
    ipra_simpa_inst [divisibleSourceColumn, Fm.subst_imp, subst_lt, subst_entry, subst_divisibleResidueRow, Z] using
      Prf.allE i known
  let Φ := divisibleResidueRow (Syn.shift q) (Syn.shift D) (Syn.shift b) (var 0)
  have older : Γ ⊢[PRAAx] Φ.subst (Syn.inst (entry Z i)) := by
    simpa only [Φ, subst_divisibleResidueRow, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using row.impE hi
  simpa only [Φ, subst_divisibleResidueRow, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    Prf.eqSubst1 Φ (source_column_at A m j i hi) older

/-- The literal full carried column preserves the prior source divisibility
formula at the same modulus. -/
theorem monic_scaled_carry_preserves_column (q D F S A a n c j b t : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hj : Γ ⊢[PRAAx] lt j n) (hb : Γ ⊢[PRAAx] le one b) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let r := choosePivot P C (sourceColumn A n c) n
    let B := scaledCarryTable P C A a n c
    (Γ ⊢[PRAAx] Q ≐ b*t) →
    (Γ ⊢[PRAAx] lt r n) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d b (sourceColumn A n j) n) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d b (sourceColumn B n j) n) := by
  dsimp only; intro precision live old
  have hq' := hq.shift.shift; have hD' := hD.shift.shift; have hF' := hF.shift.shift
  have hj' := hj.shift.shift; have hb' := hb.shift.shift
  have prec := precision.shift.shift; have live' := live.shift.shift; have before := old.shift.shift
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift] at hq' hD' hF' hj' hb' prec live' before ⊢
  exact .andI
    (lt_congr (entry_congr (source_column_at _ _ _ _ Prf.hyp1) (.eqRefl (var 0))).eqSymm (.eqRefl _)
      (scaled_carry_coordinate_reduced _ _ _ _ _ _ _ _ _
        (raw_packet_modulus_positive _ _ _ _ (le_trans le_one_two hq'.wk.wk)) Prf.hyp1 hj'.wk.wk Prf.hyp0 live'.wk.wk))
    ((congrAp2 remF (entry_congr (source_column_at _ _ _ _ Prf.hyp1) (.eqRefl (var 0))) (.eqRefl _)).eqTrans
      (monic_scaled_carry_preserves_divisibility_at _ _ _ _ _ _ _ _ _ _ _ _ _
        hq'.wk.wk hD'.wk.wk hF'.wk.wk Prf.hyp1 hj'.wk.wk hb'.wk.wk prec.wk.wk live'.wk.wk Prf.hyp0
        (divisible_source_column_cell_at _ _ _ _ _ _ _ Prf.hyp1 before.wk.wk)
        (divisible_source_column_cell_at _ _ _ _ _ _ _ live'.wk.wk before.wk.wk)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnDivisibility
