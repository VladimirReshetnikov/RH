import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceVectorColumns

/-! Any stable basis for the charged operator gives the whole trace rectangle. The original vector test also supplies such a basis. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLatticeSource (integers subst_integers)
open TerminalLatticeBlocks (satisfiesMonic ascending subst_ascending)
open TerminalLatticeSpan (extend nonsingular representation subst_monic)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexedCompanion (unit subst_unit companion subst_companion)
open TerminalLatticeCyclic (local_generator replace_product initial_prefix exact_moments integer_rank annihilates)
open TerminalIndexSplit (chargedAction subst_chargedAction charged_central charged_matrix charged_vector
  vectorWitness arithmeticTable arithmetic_at primeRectangle sourceOperator)
open TerminalLatticeDescent (settled limit bounded)
open TerminalTraceRecovery (hankel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem of_monic (p Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] satisfiesMonic p Y m) : Γ ⊢[PRAAx] admits p Y m := by
  ipra_obtain e := h with [hp] using [subst_prime,subst_admits]
  ipra_scope C sh Δ shifting [p,Y,m]
  have u := (TerminalStandardPower.basis p' m' hp).andE₁
  exact offer _ _ _ _ _ (.andI (nonsingular p' Y' _ _ hp u)
    (extend p' Y' (unit m') m' C hp u e.andE₁ e.andE₂))

variable (s : SourceData) (τ h r : PTm 1) (a : Data 1)

theorem of_vector (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hV : Γ ⊢[PRAAx] vectorWitness p (chargedAction s τ h r a p x) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] admits p (chargedAction s τ h r a p x) (scalarAt a.degree x) :=
  of_monic _ _ _ hp (charged_vector _ _ _ _ _ _ _ hp hm hV)

theorem rectangle (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (i : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (w : Γ ⊢[PRAAx] admits p (chargedAction s τ h r a p x) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] primeRectangle s τ h r a (arithmeticTable a) p x
      (sourceOperator (scalarAt a.modulus x) (scalarAt a.degree x)) (scalarAt a.degree x) :=
  replace_product _ _ _ _ _ _ _ (SpreadMatrixTrace.flip (charged_matrix s τ h r a p x hm))
    (mixed _ _ _ _ _ _ hp (charged_central s τ h r a p x hm) (local_generator _ _ _ hp hm i) w)

#print axioms of_monic
#print axioms of_vector
#print axioms rectangle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
