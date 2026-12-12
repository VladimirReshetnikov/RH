import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftAggregate

/-! The branching matrix acts once, after summing the last vectors.
Control the residual between that restricted vector and the observed
column entry by entry. The branching estimate is needed only at the
vector returned by the finite program. -/

set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalRightMapRank (rightMap)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply multiply_monotone multiply_guard)
open RationalConvexSecants (scale)
open RationalIntegerNormalization (normalize_preserves_value)
open TerminalGramProducer (ratio)
open TerminalLiftResidual (norm close error transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def restrict (x m B b : PTm n) := rightMap B (s.sum x m) b (s.width x m) one

def branching (x m B b P Q : PTm n) :=
  rationalLE (norm (s.restrict x m B b) b zero)
    (multiply (ratio P Q) (norm (s.sum x m) (s.width x m) zero))

def bound (I D x m P Q : PTm n) := multiply (ratio P Q) (s.budget I D x m)

def test (I D x m B b P Q c d V j : PTm n) :=
  s.allTuples I D x m ⋏ le one Q ⋏ le one d ⋏
  s.branching x m B b P Q ⋏ close V (s.restrict x m B b) b j zero c d ⋏
  rationalLE (error b c d) (s.bound I D x m P Q)

ipra_subst restrict
ipra_subst branching [ratio]
ipra_subst bound [ratio]
ipra_subst test

theorem restricted (I D x m B b P Q : PTm n)
    (h : Γ ⊢[PRAAx] s.allTuples I D x m)
    (hq : Γ ⊢[PRAAx] le one Q)
    (hb : Γ ⊢[PRAAx] s.branching x m B b P Q) :
    Γ ⊢[PRAAx] rationalLE (norm (s.restrict x m B b) b zero) (s.bound I D x m P Q) :=
  transitive hb (multiply_monotone (ratio P Q) (norm (s.sum x m) (s.width x m) zero)
    (s.budget I D x m) (nonnegative_of_representation _ _ _ hq
    (normalize_preserves_value (ZT.ofNat P) _ hq)) (s.estimate I D x m h))

theorem observed (I D x m B b P Q c d V j : PTm n)
    (h : Γ ⊢[PRAAx] s.test I D x m B b P Q c d V j) :
    Γ ⊢[PRAAx] rationalLE (norm V b j) (scale (PTm.num 4) (s.bound I D x m P Q)) := by
  have rest := h.andE₂.andE₂.andE₂
  have cap := s.restricted I D x m B b P Q h.andE₁ h.andE₂.andE₁ rest.andE₁
  exact transfer V (s.restrict x m B b) b j zero c d (s.bound I D x m P Q)
    h.andE₂.andE₂.andE₁ rest.andE₂.andE₁ cap rest.andE₂.andE₂
    (multiply_guard (ratio P Q) (s.budget I D x m))

#print axioms restricted
#print axioms observed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
