import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceAlignmentStage
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceInitial

/-! Bounded induction connects every active source matrix to the
reconstructed projection of the same original marked matrix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceAlignmentThrough

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit)
open HeckeColengthSmithElimination (smithElimination smithStateField smithState subst_smithState)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant subst_smithStateDeterminant smithDeterminantPaid subst_smithDeterminantPaid)
open HeckeColengthSmithSourceAlignment (activeColumnsAgree active_columns_agree_reflect)
open HeckeColengthSmithSourceAlignmentStage
  (smithSourceAlignmentBit subst_smithSourceAlignmentBit monic_smith_paid_source_alignment_step)
open HeckeColengthSmithSourceColumns (smithColumnPrefix)
open HeckeColengthSmithSourceInitial (monic_smith_source_alignment_zero)

set_option autoImplicit false
set_option maxHeartbeats 890000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Every actual bounded stage reads the same active coordinates as
its reconstructed projection of the original matrix. The original paid
Smith input supplies the complete invariant with a single bounded induction. -/
theorem monic_smith_paid_source_alignment (p D S A n U H W N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (bound : Γ ⊢[PRAAx] le N n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let state := smithElimination P C p cap A n U N
    let cols := smithColumnPrefix P C p cap A n U N
    let B := smithBasisPrefix P C p cap A n U N
    let orig := residueMatrixProductRect P C B A n n
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] activeColumnsAgree (modulus P) (width P) (smithStateField state 0) orig cols (smithStateField state 1)) := by
  intro cap q C P state cols B orig input paid
  have closed : Γ ⊢[PRAAx] smithSourceAlignmentBit P C p cap A n U N ≐ one := by
    ipra_qfind_upto N with
      (smithSourceAlignmentBit (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift cap)
        (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0) ≐ one)
    · have cp : Γ ⊢[PRAAx] le two q := le_trans (prime_of_test hpc).andE₁
        (le_base_pw (Order.lt_succ_of_le (zero_le H)))
      exact (active_columns_agree_reflect _ _ _ _ _ _).iffMpr
        (monic_smith_source_alignment_zero q D (prescribedMonicWord p cap D) S p cap A n U cp hD
          (lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two cp)))
    · ipra_step [hI, hlt] with [hpc, hD, found, bound, input, paid] using [cap, q, C, P, modulus, width]
      exact monic_smith_paid_source_alignment_step _ _ _ _ _ _ _ _ (var 0) hpc hD found
        (lt_of_lt_of_le hlt bound) input paid hI
  exact (active_columns_agree_reflect (modulus P) (width P) (smithStateField state 0) orig cols
    (smithStateField state 1)).iffMp closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceAlignmentThrough
