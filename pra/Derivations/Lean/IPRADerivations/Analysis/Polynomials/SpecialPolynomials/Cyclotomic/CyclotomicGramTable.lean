import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticGramBox
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceBox

/-! # A table of short regular frames supplies its own two arrays

The row filter receives the metric and dimensions as well as the
payload x. Y reads the frame from a row and V reads a rational
column from that row and a block index. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)
open LeanProofs.IPRA.QBody (unitDual subst_unitDual)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalProjectedEnergy (shortFrame gramArray translatedArray gram_energy)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gramArgs (H P U x : PTm n) := RationalProjectedEnergy.frameArgs H U (two*phi P) x

ipra_subst gramArgs [RationalProjectedEnergy.subst_frameArgs,phi]

def shortFrames (Y V mask : PTm 2) (N H P U E x : PTm n) :=
  onRows mask N (gramArgs H P U x) (shortFrame Y V (Syn.shift H) (Syn.shift U)
    (two*phi (Syn.shift P)) (Syn.shift E) (Syn.shift x) (var 0))

theorem gram_table_energy (Y V mask : PTm 2) (N H P U E w b x : PTm n)
    (d : Γ ⊢[PRAAx] unitDual H (two*phi P))
    (ht : Γ ⊢[PRAAx] matTrace H (two*phi P) ≐ natCode w)
    (hf : Γ ⊢[PRAAx] le one (phi P))
    (cap : Γ ⊢[PRAAx] le (E*(E*((U*(two*phi P))*(U*w)))) (b*b))
    (a : Γ ⊢[PRAAx] shortFrames Y V mask N H P U E x) :
    Γ ⊢[PRAAx] energyPairs (gramArray Y) (translatedArray Y V) mask N H P U b (gramArgs H P U x) := by
  have frame := step_of_all a
  simp only [Syn.shift,subst_gramArgs] at frame
  unfold energyPairs onRows
  ipra_enter [_hi,_ai] with [d,ht,hf,cap] using [subst_unitDual,subst_matTrace,subst_natCode,
    subst_gramArgs,phi]
  exact gram_energy Y V _ _ _ _ _ _ _ _ d.andE₁ d.andE₂.andE₁ ht hf cap frame

#print axioms subst_gramArgs
#print axioms gram_table_energy

end LeanProofs.IPRA.Analysis.CyclotomicFrame
