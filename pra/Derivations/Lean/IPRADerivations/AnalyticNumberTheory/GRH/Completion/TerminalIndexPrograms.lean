import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexDeterminants
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexChoice

/-! Construct both prime-indexed inverse lists and their losses from
the forward polynomial matrices. The same programs work at every
prime, including under the binders of the ordinary source. -/

set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalIndexEffective (request)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseAt (a : Data 1) (r : PTm 1) (A d : PTm 2) :=
  solve (atInput a (var 1)) (scalarAt r (var 1)) A d

theorem inverse_at (a : Data 1) (r : PTm 1) (A d : PTm 2) (p x : PTm n) :
    inst2 (inverseAt a r A d) p x =
      solve (atInput a x) (scalarAt r x) (inst2 A p x) (inst2 d p x) := by
  simp only [inverseAt,solve,det,inst2,atInput,Data.F,TerminalCrossScalar.subst_rows,
    TerminalLocalPair.subst_scalar,TerminalInverseColumn.subst_inverse,
    RationalMonicScalarNorm.subst_multiplicationMatrix,subst_scalarAt,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

variable (s : SourceData) (P τ h r : PTm 1)

def costAt := ZB.ofNat (request s P τ h (var 0 : PTm 2) (var 1))

theorem cost_at (p x : PTm n) :
    (costAt s P τ h).val p x = ZT.ofNat (request s P τ h p x) := by
  simp only [costAt,ZB.ofNat,ZB.val,ZT.ofNat,inst2,PTm.subst_zero,TerminalEffectivePrice.subst_request,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

def programs (a : Data 1) (mask L R A d B e : PTm 2) : Tables :=
  ⟨mask,L,R,inverseAt a r A d,inverseAt a r B e,costAt s P τ h,costAt s P τ h⟩

#print axioms inverse_at
#print axioms cost_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
