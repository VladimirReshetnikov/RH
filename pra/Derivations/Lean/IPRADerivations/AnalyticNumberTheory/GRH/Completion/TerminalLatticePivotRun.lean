import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotDrop

/-! After n replacements the basis has stabilized or its
determinant valuation has fallen by at least n. -/

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalLocalReplacement (replace subst_replace)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexedCompanion (unit subst_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def seed : PTm 1 := unit (sndT (var 0))
private def next : PTm 3 :=
  let a := fstT (var 2)
  pivot (fstT a) (sndT a) (var 1) (sndT (var 2))

def run (p X m j : PTm n) := ap2 (rec2 seed next) j (pairT (pairT p X) m)
def progress (p X m B j : PTm n) :=
  nonzero (determinant B m) ⋏ (fixed p X B m ⋎ zle (order p B m) (-ZT.ofNat j))

ipra_subst run
ipra_subst progress

theorem start (p X m : PTm n) : Γ ⊢[PRAAx] run p X m zero ≐ unit m := by
  refine (rec2_zero seed next (pairT (pairT p X) m)).eqTrans ?_
  ipra_eval [seed]

theorem advance (p X m j : PTm n) :
    Γ ⊢[PRAAx] run p X m (succ j) ≐ pivot p X (run p X m j) m := by
  refine (rec2_succ seed next j (pairT (pairT p X) m)).eqTrans ?_
  ipra_eval [next]

private theorem step (p X m B j : PTm n)
    (h : Γ ⊢[PRAAx] progress p X m B j) :
    Γ ⊢[PRAAx] progress p X m (pivot p X B m) (succ j) := by
  refine .andI (pivot_nonsingular _ _ _ _ h.andE₁) ?_
  ipra_cases (change p X B m) as [stop,lower] with [h]
  · refine .orI₁ ?_
    ipra_rw [stops p X B m stop]
    exact stop
  · ipra_cases h.andE₂ as [old,drop] with [lower]
    · refine .orI₁ ?_
      ipra_rw [stops p X B m old]
      exact old
    · refine .orI₂ ?_
      ipra_rw [lower.andE₁]
      change _ ⊢[PRAAx] zle (order p (move p X B m) m) (-ZT.ofNat (succ j))
      ipra_zle zsl drop + zsl lower.andE₂

theorem descent (p X m j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] progress p X m (run p X m j) j := by
  ipra_induct_upto j (by unfold progress fixed order nonzero zle; exact ⟨trivial,⟨trivial,trivial⟩⟩)
    using [subst_run,subst_progress]
  · ipra_rw [start]
    have u := TerminalStandardPower.basis p m hp
    refine .andI u.andE₁ (.orI₂ ?_)
    unfold order
    ipra_zle 0 with -ZT.toZ_eq u.andE₂
  · ipra_step [ih,_hi] using [subst_run,subst_progress]
    ipra_rw [advance]
    exact step _ _ _ _ _ ih

#print axioms start
#print axioms advance
#print axioms descent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
