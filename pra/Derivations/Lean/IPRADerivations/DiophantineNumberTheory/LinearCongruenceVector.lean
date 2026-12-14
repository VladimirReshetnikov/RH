import IPRADerivations.DiophantineNumberTheory.LinearCongruenceSolver
import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.EvalTactics

/-! # Coordinatewise solutions of linear congruences

Use the same coefficient c and modulus q for each of the D entries
of the right hand side. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def solveVectorBody : PTm 2 :=
  let a := fstT (var 1)
  solve (fstT a) (sndT a) (entry (sndT (var 1)) (var 0))

def solveVector (q D c B : PTm n) :=
  sequence solveVectorBody D (pairT (pairT q c) B)
ipra_subst solveVector [subst_sequence]

theorem solve_vector_at (q D c B l : PTm n) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (solveVector q D c B) l ≐ solve q c (entry B l) := by
  refine (sequence_decode solveVectorBody hl).eqTrans ?_
  ipra_eval [solveVectorBody,subst_solve,subst_entry]

#print axioms subst_solveVector
#print axioms solve_vector_at

end LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
