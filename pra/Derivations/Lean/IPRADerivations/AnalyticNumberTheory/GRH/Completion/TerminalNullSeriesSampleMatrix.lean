import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleScalar

/-! The raw sample matrix uses the original linear cells before
introducing quotient tables. The inverse fraction is fixed by the
column and is independent of the sampled coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed wellFormed subst_wellFormed)
open RationalRepresentations (represents_multiply)
open RationalGaussianEmbedding (scalarOne)
open RationalAlgebra (multiply_associative)
open TerminalJetExponential (divisor divisor_positive subst_divisor)
open RationalArithmetic (multiply_guard)
open Primes (prime)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearSamples (p D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2) (J : PTm 1)
    (B : PTm 2) (m R k r H : PTm 1) : PTm 3 :=
  let i := var 0
  let x := var 2
  linearCell (twoShifts p) (twoShifts D) (twoShifts I) (inst2 W i x) (twoShifts N)
    (inst2 A i x) (twoShifts J) (inst2 B i x) (twoShifts m) (twoShifts R) (twoShifts k)
    (twoShifts r) (twoShifts H) (var 1)

theorem linear_samples_at (p D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2) (J : PTm 1)
    (B : PTm 2) (m R k r H i s : PTm 1) :
    inst3 (linearSamples p D I W N A J B m R k r H) i s (var 0) =
      linearCell p D I (inst2 W i (var 0)) N (inst2 A i (var 0)) J (inst2 B i (var 0)) m R k r H s := by
  simp only [linearSamples,inst3,subst_linearCell,read_two_shifts,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

def columnInverse (p V D I N J m R k H G Z C s : PTm n) :=
  inverseFactor p V D (sharedSlot p V D I N J m R k H G Z C s)
ipra_subst columnInverse

theorem record_scalar_ratio (p V D I W N A J B m R k r H G Z C U s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s (seriesCount p N J m R H))
    (e : Γ ⊢[PRAAx] linearCell p D I W N A J B m R k r H s ≐
      powerTerm p V D (entry (sampleRecords p V D I W N A J B m R k r H G Z C U) s)) :
    Γ ⊢[PRAAx] powerScalar (entry (sampleRecords p V D I W N A J B m R k r H G Z C U) s) ≐
      multiply (linearCell p D I W N A J B m R k r H s)
        (columnInverse p V D I N J m R k H G Z C s) := by
  let T := seriesStride p N J m R H
  let Y := spotTables p N J m R k H G Z C U
  exact routed_scalar p V D I W N A J B m R k r (quo s T) (rem s T) (entry Y s) G Z C U _ _ hp
    (spot_table_at _ _ _ _ _ _ _ _ _ _ _ _ hs)
    (series_record_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs) (.eqRefl _) e

#print axioms linear_samples_at
#print axioms record_scalar_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
