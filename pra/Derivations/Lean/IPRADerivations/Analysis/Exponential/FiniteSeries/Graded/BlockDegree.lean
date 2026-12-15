import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.BlockProducts

/-! Count all occurrences in every powered block. The last occurrence of each block alone supplies a uniform lower bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.GradedExponential.BlockDegree

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.PowerBlocks
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GRH.TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open LeanProofs.IPRA.Combinatorics.Multinomial (coordinate_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mass (p J B m : PTm n) := totalDegree (blockMap blockGrade p J B m) m
ipra_subst mass [totalDegree,subst_blockMap]

theorem mass_at (p J B m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (totalDegree (entry B i) (pw p (entry J i))) (mass p J B m) :=
  le_congr (block_grade_at _ _ _ _ _ hi) (.eqRefl _) (coordinate_bound _ _ _ hi)

def lastDegrees (p J B m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ le (Syn.shift p + one)
    (entry (entry (Syn.shift B) (var 0))
      (pred (pw (Syn.shift p) (entry (Syn.shift J) (var 0))))))
ipra_subst lastDegrees [Syn.subst_shift,Syn.shift_subst,subst_entry,PTm.subst_pred]

theorem last_degree_at (p J B m i : PTm n) (h : Γ ⊢[PRAAx] lastDegrees p J B m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (p+one) (entry (entry B i) (pred (pw p (entry J i)))) := by
  ipra_elim h at i with [hi] using [lastDegrees,subst_entry,PTm.subst_pred]

theorem mass_lower (p J B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] lastDegrees p J B m) :
    Γ ⊢[PRAAx] le ((p+one)*m) (mass p J B m) := by
  refine le_trans ?_ (block_grade_sum _ _ _ _ (le_trans Common.one_le_two hp.andE₁))
  refine le_congr (mul_comm m (p+one)) (.eqRefl _) (uniform_bound_le_sum degreeBody ?_)
  ipra_enter [hi] with [h] using [subst_lastDegrees,subst_blockMap]
  rw [degree_body_at]
  exact le_congr (.eqRefl _) (block_last_at _ _ _ _ _ hi).eqSymm (last_degree_at _ _ _ _ _ h hi)

#print axioms mass_at
#print axioms last_degree_at
#print axioms mass_lower

end LeanProofs.IPRA.Analysis.GradedExponential.BlockDegree
