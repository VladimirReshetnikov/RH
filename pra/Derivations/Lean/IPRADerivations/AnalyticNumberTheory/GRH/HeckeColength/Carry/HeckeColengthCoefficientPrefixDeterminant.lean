import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryCoefficientDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCoefficientPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefixDeterminant

/-! The determinant of the actual accumulated original coefficient matrix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefixDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthCarryCoefficientDeterminant (monic_carry_coefficient_mul_det_at)
open HeckeColengthCoefficientPrefix (carryCoefficientPrefix subst_carryCoefficientPrefix
  carry_coefficient_prefix_succ carry_coefficient_prefix_zero)
open HeckeColengthColumnPrefix (carryColumnPrefix)
open HeckeColengthColumnPrefixDeterminant (columnExponentSum determinantDigit determinant_digit_congr
  shift_divisible_first monic_prefix_det_scale_of_step)
open HeckeColengthColumnPrefixLive (monic_prescribed_column_prefix_live)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn unitVector)
open HeckeColengthResidueMatrixIdentity (residueIdentity)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 670000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The cumulative coefficient determinant is the empty coefficient
determinant multiplied by the prime power at the sum of source exponents. -/
theorem monic_coefficient_prefix_det_scale_at (p D S A E m H N l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N m) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C (carryCoefficientPrefix P C A p E m N) m l ≐
      rem (pw p (columnExponentSum E N) * determinantDigit P C (residueIdentity P m) m l) (modulus P)) := by
  intro q C P first hl
  let seq : PTm (k+1) :=
    carryCoefficientPrefix (Syn.shift P) (Syn.shift C) (Syn.shift A) (Syn.shift p) (Syn.shift E) (Syn.shift m) (var 0)
  have hzero : Γ ⊢[PRAAx] Syn.subst (Syn.inst zero) seq ≐ residueIdentity P m := by
    simp only [seq, subst_carryCoefficientPrefix, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact carry_coefficient_prefix_zero P C A p E m
  have res := monic_prefix_det_scale_of_step p D S (residueIdentity P m) E m H N l seq hpc hD found hl hzero
    (fun hpc' hD' found' hq' fit hl' hP' hC' => by
      let P' := rawPacketFromTensor (pw (Syn.shift p) (succ (Syn.shift H))) (Syn.shift D)
        (monicProductWord (pw (Syn.shift p) (succ (Syn.shift H))) (Syn.shift D)
          (prescribedMonicWord (Syn.shift p) (succ (Syn.shift H)) (Syn.shift D))) (Syn.shift S)
      let C' := monicProductWord (pw (Syn.shift p) (succ (Syn.shift H))) (Syn.shift D)
        (prescribedMonicWord (Syn.shift p) (succ (Syn.shift H)) (Syn.shift D))
      have jLt : _ ⊢[PRAAx] lt (var 0) (Syn.shift m) := lt_of_lt_of_le Prf.hyp0 (Order.shift_le hN).wk
      have live := monic_prescribed_column_prefix_live (Syn.shift p) (Syn.shift D) (Syn.shift S)
        (Syn.shift A) (Syn.shift E) (Syn.shift m) (Syn.shift H) (var 0) hpc' hD' found' jLt
        (shift_divisible_first p D S A m H N first)
      let X := carryColumnPrefix P' C' (Syn.shift A) (Syn.shift p) (Syn.shift E) (Syn.shift m) (var 0)
      let K := carryCoefficientPrefix P' C' (Syn.shift A) (Syn.shift p) (Syn.shift E) (Syn.shift m) (var 0)
      have nextK := carry_coefficient_prefix_succ (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
        P' C' (Syn.shift A) (Syn.shift p) (Syn.shift E) (Syn.shift m) (var 0)
      have scale := monic_carry_coefficient_mul_det_at (pw (Syn.shift p) (succ (Syn.shift H)))
        (Syn.shift D) (prescribedMonicWord (Syn.shift p) (succ (Syn.shift H)) (Syn.shift D))
        (Syn.shift S) (unitVector P') X K (pw (Syn.shift p) (entry (Syn.shift E) (var 0)))
        (Syn.shift m) (var 0) (Syn.shift l) hq' hD' fit live hl'
      simp only [seq, subst_carryCoefficientPrefix, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      simpa only [P, C, q, P', C', hP', hC', determinantDigit, K] using
        (determinant_digit_congr P' C' (Syn.shift m) (Syn.shift l) nextK).eqTrans scale)
  simp only [seq, subst_carryCoefficientPrefix, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at res
  exact res

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCoefficientPrefixDeterminant
