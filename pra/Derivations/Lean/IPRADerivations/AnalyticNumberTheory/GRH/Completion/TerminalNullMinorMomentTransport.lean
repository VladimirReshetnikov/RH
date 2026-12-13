import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentResponse

/-! Sum the actual moments and compare the resulting natural
number with the weighted twist. The input retains the source residue. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open HeckeColengthResidueSums (coordinateBody)
open MinorLift (transform)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def transformed (H k l X : PTm 1) :=
  combination a.p a.degree a.S H (a.commonFactor H k) (pw a.p a.J) X (codeCount a) l

theorem response_value (g : Generated M x) (H k l X : PTm 1) (hp : prime a.p ∈ theory M x) :
    (response a H k l X ≐ natCode (transformed a H k l X)) ∈ theory M x := by
  have eq : (response a H k l X ≐ RationalFiniteSum.sum (natCode (coordinateBody amount twisted))
      (codeCount a) (pairT (output a H k X) l)) ∈ theory M x := by
    refine Blend.sum_in_model g _ _ _ _ _ ?_
    intro i hi
    have ctx := prepend hp (prepend hi (by simp [Uses] : Uses (theory M x) []))
    exact close (maximal M x) ctx (response_at a H k l X i (item ctx 0) (item ctx 1))
  have ctx := prepend eq (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx ((item ctx 0).eqTrans (RationalSumConstants.sum_nat_codes _ _ _))

def inserted (H X : PTm 1) :=
  input (pw a.p (succ H)) a.degree (pw a.p a.J) X (codeCount a)

theorem inserted_at {Δ : List (Fm PTm 1)} (H X i : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hi : Δ ⊢[PRAAx] lt i (codeCount a)) :
    Δ ⊢[PRAAx] rem (entry (inserted a H X) (pw a.p a.J * i)) (pw a.p (succ H)) ≐
      rem (entry X i) (pw a.p (succ H)) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have hd := pw_one_le pos a.J
  have h := input_at (pw a.p (succ H)) a.degree _ X _ i hd hi (Order.mul_lt_mul_left hd hi)
  exact (congrAp2 remF h (.eqRefl _)).eqTrans
    (Division.rem_idempotent (Common.pos_of_one_le (pw_one_le pos _)))

#print axioms response_value
#print axioms inserted_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
