import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithKilledColumnStage

/-! For every bounded stage, an actual missing original column is
zero on the computed surviving basis rows. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumnThrough

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithActiveColumnSearch (active_column_of_address)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit)
open HeckeColengthSmithColumnHistory (smithColumnLive)
open HeckeColengthSmithElimination (smithElimination smithStateField smithState subst_smithState)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant subst_smithStateDeterminant smithDeterminantPaid subst_smithDeterminantPaid)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithKilledColumnStage (monic_smith_paid_killed_column_step)
open HeckeColengthSmithKilledColumnTest (smithKilledColumn subst_smithKilledColumn smith_zero_column_reflect)
open HeckeColengthSmithKilledColumns (smithZeroColumn)
open HeckeColengthSmithSourceColumns (smithColumnPrefix smith_column_prefix_zero_at)

set_option autoImplicit false
set_option maxHeartbeats 870000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem smith_initial_killed_column (P C p H A n U j : PTm k)
    (live : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] smithKilledColumn P C p H A n U zero j := by
  let w := smithStateField (smithElimination P C p H A n U zero) 1
  let cols := smithColumnPrefix P C p H A n U zero
  have size : Γ ⊢[PRAAx] w ≐ n :=
    (smith_elimination_width P C p H A n U zero).eqTrans (monus_zero n)
  have presence : Γ ⊢[PRAAx] smithColumnLive P C p H A n U zero j :=
    active_column_of_address cols w j j (lt_congr (.eqRefl j) size.eqSymm live)
      (smith_column_prefix_zero_at P C p H A n U j live)
  exact .impI (.botE _ (Prf.hyp0.impE presence.wk))

/-- At any actual stage the missing original column is zero in the
literal product of the surviving basis and the original matrix. -/
theorem monic_smith_paid_killed_column (p D S A n U H W N j : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (bound : Γ ⊢[PRAAx] le N n)
    (hj : Γ ⊢[PRAAx] lt j n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let state := smithElimination P C p cap A n U N
    let B := smithBasisPrefix P C p cap A n U N
    let orig := residueMatrixProductRect P C B A n n
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] neg (smithColumnLive P C p cap A n U N j)) →
    (Γ ⊢[PRAAx] smithZeroColumn (width P) orig (smithStateField state 1) j) := by
  intro cap q C P state B orig input paid absent
  have complete : Γ ⊢[PRAAx] smithKilledColumn P C p cap A n U N j := by
    ipra_qfind_upto N with
      (smithKilledColumn (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift cap)
        (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0) (Syn.shift j))
      (⟨⟨trivial, trivial⟩, trivial⟩)
    · exact smith_initial_killed_column P C p cap A n U j hj
    · ipra_step [hI, hlt] with [hpc, hD, found, bound, hj, input, paid] using [cap, q, C, P, modulus, width]
      exact monic_smith_paid_killed_column_step _ _ _ _ _ _ _ _ (var 0) _ hpc hD found
        (lt_of_lt_of_le hlt bound) hj input paid hI
  exact (smith_zero_column_reflect (width P) orig (smithStateField state 1) j).iffMp (complete.impE absent)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumnThrough
