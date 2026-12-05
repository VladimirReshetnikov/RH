import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefixStep

/-! The computed successor satisfies its whole prescribed column restriction. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixChosen

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryScale (scaled_carry_coordinate_reduced)
open HeckeColengthColumnPrefix (carryColumnPrefix subst_carryColumnPrefix carry_column_prefix_succ)
open HeckeColengthColumnPrefixLive (monic_prescribed_column_prefix_live)
open HeckeColengthColumnPrefixStep (monic_prescribed_column_prefix_step_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The newly carried column is reduced and divisible at every live row
and residue coordinate. -/
theorem monic_prescribed_column_prefix_chosen (p D S A E m H N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] lt N m)
    (he : Γ ⊢[PRAAx] le (entry E N) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let B := carryColumnPrefix P C A p E m (succ N)
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) (pw p (entry E N)) (sourceColumn B m N) m) := by
  dsimp only; intro first
  have hpc' := hpc.shift.shift; have hD' := hD.shift.shift; have found' := found.shift.shift
  have hN' := hN.shift.shift; have he' := he.shift.shift; have first' := first.shift.shift
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift] at hpc' hD' found' hN' he' first' ⊢
  exact .andI
    (lt_congr ((entry_congr (source_column_at _ _ _ _ Prf.hyp1) (.eqRefl (var 0))).eqTrans
      (entry_congr (entry_congr (entry_congr (carry_column_prefix_succ _ _ _ _ _ _ _) (.eqRefl _)) (.eqRefl _)) (.eqRefl _))).eqSymm
      (.eqRefl _) (scaled_carry_coordinate_reduced _ _ _ _ _ _ _ _ _
        (raw_packet_modulus_positive _ _ _ _ (pw_one_le (le_trans le_one_two (prime_of_test hpc'.wk.wk).andE₁) _))
        Prf.hyp1 hN'.wk.wk Prf.hyp0
        (monic_prescribed_column_prefix_live _ _ _ _ _ _ _ _
          hpc'.wk.wk hD'.wk.wk found'.wk.wk hN'.wk.wk first'.wk.wk)))
    ((congrAp2 remF (entry_congr (source_column_at _ _ _ _ Prf.hyp1) (.eqRefl (var 0))) (.eqRefl _)).eqTrans
      (monic_prescribed_column_prefix_step_at _ _ _ _ _ _ _ _ _ _
        hpc'.wk.wk hD'.wk.wk found'.wk.wk hN'.wk.wk Prf.hyp1 he'.wk.wk first'.wk.wk Prf.hyp0).andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixChosen
