import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChecks

/-! The prime-local program reads the frames and the prescribed
gain and loss exponents. All auxiliary polynomials, inverses and
simultaneous basis vectors are computed inside the program. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalIndexSplit (identity allowed basisFor local_from_allowance)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1)

open TerminalEffectiveColumns (tests)
open TerminalInverseCheck (witness)
open TerminalLatticeSpan (localBasis)
open TerminalStandardBasis (simple exceptions chosen)
open private subst_gain from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePrograms

ipra_subst witness [TerminalCrossScalar.subst_rows,TerminalInverseColumn.subst_inverse,
  RationalMonicScalarNorm.subst_multiplicationMatrix]
ipra_subst localBasis [TerminalLatticeSpan.subst_chargedBasis,subst_witness,RationalPrimeValuation.subst_ratio]
ipra_subst determinantBasis [basisFor,subst_localBasis,TerminalIndexSplit.det,TerminalIndexSplit.changed,
  TerminalCorrectedGram.Data.D,TerminalCorrectedGram.Data.pairing,TerminalCorrectedGram.Data.F,
  TerminalLocalPair.subst_scalar,TerminalCrossGram.subst_gram,TerminalCrossScalar.subst_rows,
  atInput,subst_inst2,subst_scalarAt,subst_gain,TerminalEffectivePrice.subst_request]

def selectedProgram : PTm 2 := f.determinantBasis a s τ h r (var 0) (var 1)

theorem selectedProgram_at (p x : PTm n) :
    inst2 (f.selectedProgram a s τ h r) p x = f.determinantBasis a s τ h r p x := by
  simp only [selectedProgram,inst2,subst_determinantBasis,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

variable (g v : PTm 2)

def selectedNeeded (N x : PTm n) :=
  let z := Syn.shift x
  let b := a.field r
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      (var 0) z (scalarAt (b.A r) z) (scalarAt a.degree z)) ⟶
    f.checks a s τ h r (var 0) z)

theorem exceptional_selected (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.selectedNeeded a s P τ h r g v N x) :
    Γ ⊢[PRAAx] exceptions s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree (f.selectedProgram a s τ h r) N x := by
  dsimp only [exceptions]
  ipra_enter [hi,hp,bad] with [hm,hr,hc] using [subst_original,subst_scalarAt]
  have t := ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  rw [selectedProgram_at]
  exact f.local_checked a s P τ h r g v (var 0) (Syn.shift x) hp hm hr hc t

theorem all_from_selected (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.selectedNeeded a s P τ h r g v N x) :
    let b := a.field r
    Γ ⊢[PRAAx] tests s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (b.A r) a.degree
      (chosen s P τ h r (b.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (b.A r) a.degree (f.selectedProgram a s τ h r)) N x :=
  TerminalStandardBasis.reduce _ _ _ _ _ _ _ _ _ _ _ _ _
    (f.exceptional_selected a s P τ h r g v N x hm hr hc ht)

#print axioms selectedProgram_at
#print axioms all_from_selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
