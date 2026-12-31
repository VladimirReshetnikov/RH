import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTranslatedInverseColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSimultaneousApproximation

/-! # One rational approximation to the local inverse columns

For a fixed block column, patch the local prescriptions at all
primes through D. The common column is integral at every larger
prime. Its size will be controlled by an integral translation. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 37000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalApproximation (patch subst_patch patch_at patch_away)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prescription (L : PTm 2) (p Y U h t s : PTm n) :=
  inverseColumn (frame (inst2 L p t) Y (U*h)) U h s

ipra_subst prescription [subst_inverseColumn,subst_frame,subst_inst2]

def prescribe (L : PTm 2) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 4 (var 1)))
    (prescription L (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)

def inverseArgs (Y U h t s : PTm n) := pairT Y (pairT U (pairT h (pairT t s)))

ipra_subst inverseArgs [subst_pairT]

theorem prescribe_at (L : PTm 2) (p Y U h t s : PTm n) :
    Γ ⊢[PRAAx] inst2 (prescribe L) p (inverseArgs Y U h t s) ≐ prescription L p Y U h t s := by
  refine (subst_pairVector_eq (k := 4)
    (prescription L (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) p ![Y,U,h,t,s]).eqTrans ?_
  rw [subst_prescription]
  exact .eqRefl _

def patchedColumn (L : PTm 2) (Y U h D t s : PTm n) :=
  patch (prescribe L) (U*h) one D (inverseArgs Y U h t s)

ipra_subst patchedColumn [subst_patch,subst_inverseArgs]

def patched (L V : PTm 2) (Y U h D t : PTm n) :=
  let r := fun z : PTm n => Syn.shift z
  Fm.all (lt (var 0) (r U) ⟶
    inst2 V (var 0) (r t) ≐ patchedColumn L (r Y) (r U) (r h) (r D) (r t) (var 0))

ipra_subst patched [subst_inst2,subst_patchedColumn]

variable {L V : PTm 2} {p Y U h D t s : PTm n}

theorem patched_at (v : Γ ⊢[PRAAx] patched L V Y U h D t) (hs : Γ ⊢[PRAAx] lt s U) :
    Γ ⊢[PRAAx] inst2 V s t ≐ patchedColumn L Y U h D t s := by
  ipra_elim v at s with [hs] using [patched,subst_inst2,subst_patchedColumn]

theorem patched_local (hp : Γ ⊢[PRAAx] prime p) (leD : Γ ⊢[PRAAx] le p D)
    (v : Γ ⊢[PRAAx] patched L V Y U h D t) (hs : Γ ⊢[PRAAx] lt s U) :
    Γ ⊢[PRAAx] integralRect p (matSub (prescription L p Y U h t s) (inst2 V s t) (U*h) one) (U*h) one := by
  ipra_rw [patched_at v hs,←prescribe_at L p Y U h t s] using [subst_integralRect,subst_matSub,
    subst_prescription,subst_inst2,subst_patchedColumn]
  exact patch_at _ _ _ _ _ _ hp leD

theorem patched_away (hp : Γ ⊢[PRAAx] prime p) (gt : Γ ⊢[PRAAx] lt D p)
    (v : Γ ⊢[PRAAx] patched L V Y U h D t) (hs : Γ ⊢[PRAAx] lt s U) :
    Γ ⊢[PRAAx] integralRect p (inst2 V s t) (U*h) one := by
  ipra_rw [patched_at v hs] using [subst_integralRect,subst_inst2]
  exact patch_away _ _ _ _ _ _ hp gt

#print axioms prescribe_at
#print axioms subst_patched
#print axioms patched_at
#print axioms patched_local
#print axioms patched_away

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
