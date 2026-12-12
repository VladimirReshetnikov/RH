import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardBasis

/-! Choose the standard basis by a primitive recursive test before
forming powers or replacement determinants. At all other primes retain
the supplied lattice. The two branches use one fixed rational action. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit bit_subst bit_cases bit_zero_iff bounded_reflection)
open Primes (prime)
open RationalArithmetic (select select_zero select_one subst_select)
open RationalMatrixProductDeterminant (product subst_product)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEffectiveColumns (columns tests)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalLocalProfile (operator)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)
  (A m : PTm 1) (B : PTm 2)

def chosen : PTm 2 :=
  select (bit (condition s P τ h r u G V A m) var) B (unit (scalarAt m (var 1)))

theorem at_prime (p x : PTm n) :
    inst2 (chosen s P τ h r u G V A m B) p x =
      select (bit (condition s P τ h r u G V A m) ![p,x]) (inst2 B p x) (unit (scalarAt m x)) := by
  simp only [chosen,inst2,subst_select,bit_subst,subst_unit,subst_scalarAt,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def localAt (p x b : PTm n) :=
  let d := scalarAt m x
  let X := operator (scalarAt A x) d (scalarAt P x)
  columns s P τ h r u G V p x b (product X b d) d

ipra_subst localAt [subst_columns,subst_product,TerminalLocalConjugation.subst_operator,subst_scalarAt]

theorem choose (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (bad : Γ ⊢[PRAAx] neg (simple s P τ h r u G V p x (scalarAt A x) (scalarAt m x)) ⟶
      localAt s P τ h r u G V A m p x (inst2 B p x)) :
    Γ ⊢[PRAAx] localAt s P τ h r u G V A m p x (inst2 (chosen s P τ h r u G V A m B) p x) := by
  let c := condition s P τ h r u G V A m
  rw [at_prime]
  ipra_rcases Foundations.BoundedSyntax.bit_cases c ![p,x] as off | yesBit with *
  · have no := (bit_zero_iff c ![p,x]).iffMp off
    unfold c at no
    rw [test] at no
    ipra_rw [select_zero _ _ _ off] using [subst_localAt]
    exact bad.impE no
  · have yes := (bounded_reflection c ![p,x]).iffMp yesBit
    unfold c at yes
    rw [test] at yes
    ipra_rw [select_one _ _ _ yesBit] using [subst_localAt]
    exact standard _ _ _ _ _ _ _ _ _ _ _ _ _ hp yes

def exceptions (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r u G V (var 0) z (scalarAt A z) (scalarAt m z)) ⟶
    localAt s P τ h r u G V A m (var 0) z (inst2 B (var 0) z))

theorem reduce (N x : PTm n)
    (bad : Γ ⊢[PRAAx] exceptions s P τ h r u G V A m B N x) :
    Γ ⊢[PRAAx] tests s P τ h r u G V A m (chosen s P τ h r u G V A m B) N x := by
  dsimp only [tests]
  ipra_enter [hi,hp]
  exact choose _ _ _ _ _ _ _ _ _ _ _ _ _ hp ((bad.allOpen.wk.wk.impE hi).impE hp)

#print axioms reduce

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardBasis
