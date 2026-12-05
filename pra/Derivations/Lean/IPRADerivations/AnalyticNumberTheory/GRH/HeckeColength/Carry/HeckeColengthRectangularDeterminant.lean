import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularPrefixStep
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueIdentityDeterminant

/-! The actual rectangular carrying prefix has the product of its scheduled prime powers as determinant. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthCarryCoefficientDeterminant (monic_carry_coefficient_mul_det_at)
open HeckeColengthColumnPrefixDeterminant (columnExponentSum determinantDigit determinant_digit_congr
  monic_prefix_det_scale_of_step)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix subst_rectangularCoefficientPrefix
  rectangular_coefficient_prefix_zero rectangular_coefficient_prefix_succ monic_rectangular_prefix_pivot_live)
open HeckeColengthResidueIdentityDeterminant (monic_residue_identity_det_at)
open HeckeColengthResidueMatrixIdentity (residueIdentity)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 660000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The cumulative coefficient determinant is the empty coefficient
determinant multiplied by the prime power at the sum of source exponents. -/
theorem monic_rectangular_prefix_det_scale_at (p D S A E m r H N l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le N r) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C (rectangularCoefficientPrefix P C A p E m r N) m l ≐
      rem (pw p (columnExponentSum E N) * determinantDigit P C (residueIdentity P m) m l) (modulus P)) := by
  intro q C P hl
  let seq : PTm (k+1) :=
    rectangularCoefficientPrefix (Syn.shift P) (Syn.shift C) (Syn.shift A) (Syn.shift p) (Syn.shift E)
      (Syn.shift m) (Syn.shift r) (var 0)
  have hzero : Γ ⊢[PRAAx] Syn.subst (Syn.inst zero) seq ≐ residueIdentity P m := by
    simp only [seq, subst_rectangularCoefficientPrefix, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact rectangular_coefficient_prefix_zero P C A p E m r
  have res := monic_prefix_det_scale_of_step p D S (residueIdentity P m) E m H N l seq hpc hD found hl hzero
    (fun hpc' hD' found' hq' fit hl' hP' hC' => by
      let P' := rawPacketFromTensor (pw (Syn.shift p) (succ (Syn.shift H))) (Syn.shift D)
        (monicProductWord (pw (Syn.shift p) (succ (Syn.shift H))) (Syn.shift D)
          (prescribedMonicWord (Syn.shift p) (succ (Syn.shift H)) (Syn.shift D))) (Syn.shift S)
      let C' := monicProductWord (pw (Syn.shift p) (succ (Syn.shift H))) (Syn.shift D)
        (prescribedMonicWord (Syn.shift p) (succ (Syn.shift H)) (Syn.shift D))
      have jLt : _ ⊢[PRAAx] lt (var 0) (Syn.shift r) := lt_of_lt_of_le Prf.hyp0 (Order.shift_le hN).wk
      have live := monic_rectangular_prefix_pivot_live (Syn.shift p) (Syn.shift D) (Syn.shift S)
        (Syn.shift A) (Syn.shift E) (Syn.shift m) (Syn.shift r) (Syn.shift H) (var 0)
        hpc' hD' found' (Order.shift_one_le hm).wk jLt
      let K := rectangularCoefficientPrefix P' C' (Syn.shift A) (Syn.shift p) (Syn.shift E)
        (Syn.shift m) (Syn.shift r) (var 0)
      let X := residueMatrixProductRect P' C' K (Syn.shift A) (Syn.shift m) (Syn.shift r)
      have nextK := rectangular_coefficient_prefix_succ (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
        P' C' (Syn.shift A) (Syn.shift p) (Syn.shift E) (Syn.shift m) (Syn.shift r) (var 0)
      have scale := monic_carry_coefficient_mul_det_at (pw (Syn.shift p) (succ (Syn.shift H)))
        (Syn.shift D) (prescribedMonicWord (Syn.shift p) (succ (Syn.shift H)) (Syn.shift D))
        (Syn.shift S) (unitVector P') X K (pw (Syn.shift p) (entry (Syn.shift E) (var 0)))
        (Syn.shift m) (var 0) (Syn.shift l) hq' hD' fit live hl'
      simp only [seq, subst_rectangularCoefficientPrefix, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      simpa only [P, C, q, P', C', hP', hC', determinantDigit, K] using
        (determinant_digit_congr P' C' (Syn.shift m) (Syn.shift l) nextK).eqTrans scale)
  simp only [seq, subst_rectangularCoefficientPrefix, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at res
  exact res

/-- In the original local residue basis, the determinant of the
computed square carrying certificate is the scheduled scalar. -/
theorem monic_rectangular_prefix_det_at (p D S A E m r H N l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le N r) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C (rectangularCoefficientPrefix P C A p E m r N) m l ≐
      rem (pw p (columnExponentSum E N) * entry (unitVector P) l) (modulus P)) := by
  intro q C P hl
  let F := prescribedMonicWord p (succ H) D
  have hq := le_trans (prime_of_test hpc).andE₁ (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have hF := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have base := monic_residue_identity_det_at q D F S m l hq hD hF hl
  exact (monic_rectangular_prefix_det_scale_at p D S A E m r H N l hpc hD found hm hN hl).eqTrans
    (congrAp2 remF (congrMul (.eqRefl (pw p (columnExponentSum E N))) base) (.eqRefl (modulus P)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularDeterminant
