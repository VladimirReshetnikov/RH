import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurProgram
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurBalance
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurReciprocal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalSignedBound

/-! # Test a signed coefficient by its two directional sums

Compute each coefficient by a finite signed sum over nodes.
The common weight in the amplitude contains both cutoffs and
the quadrature mass. Only the two nonnegative energies have to
be compared with the corresponding frame contributions. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Analysis.SchurSum

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur (Direction CutPair balance)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalEnergyComparison (majorizes signed_bound)
open RationalSupMetric (numeratorOf denominatorOf)

structure Samples where
  signed : ZB
  pair : CutPair
  length : PTm 2
  divisor : PTm 2
  left : PTm 2
  right : PTm 2

namespace Samples

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D R P C N f i w y x q L K : PTm n} {c : PTm 2}

def checks (a : Samples) (s t : Direction n) (i N f x w y q L K D R P C : PTm n) :=
  le one q ⋏ RationalArithmetic.represents x (a.signed.sum w y) q ⋏ majorizes a.signed a.pair.amplitude w y y ⋏
  a.pair.ratios w y P C ⋏
  le (s.divisor i N*ap2 (sumF a.pair.first) w y) (s.value i f*L) ⋏
  le (t.divisor i N*ap2 (sumF a.pair.second) w y) (t.value i f*K) ⋏
  le (D*C*(L*K)) (R*P*pw q two)

theorem coefficient (a : Samples) (s t : Direction n) (hp : Γ ⊢[PRAAx] le one P)
    (test : Γ ⊢[PRAAx] a.checks s t i N f x w y q L K D R P C) :
    Γ ⊢[PRAAx] le (s.divisor i N*t.divisor i N*D*pw (zabs (numeratorOf x)) two)
      (s.value i f*t.value i f*R*pw (denominatorOf x) two) := by
  unfold checks at test
  ipra_rcases test as ⟨hq,rep,bound,ratio,first,second,scale⟩
  exact balance hq (signed_bound rep bound) hp (a.pair.estimate ratio) first second scale

def table (a : Samples) (s t : Direction n) (c : PTm 2) (N f w y D R P C : PTm n) :=
  let i := var (n := n+1) 0
  let z := Syn.shift y
  Fm.all (lt i (Syn.shift N) ⟶ a.checks (liftDir s) (liftDir t) i (Syn.shift N) (Syn.shift f)
    (inst2 c i (Syn.shift w)) (inst2 a.length i z) (pairT i z)
    (inst2 a.divisor i z) (inst2 a.left i z) (inst2 a.right i z)
    (Syn.shift D) (Syn.shift R) (Syn.shift P) (Syn.shift C))

theorem prices (a : Samples) (s t : Direction n) (hp : Γ ⊢[PRAAx] le one P)
    (test : Γ ⊢[PRAAx] a.table s t c N f w y D R P C) :
    Γ ⊢[PRAAx] localPrices s t c N f w D R := by
  unfold localPrices
  dsimp only
  ipra_enter [hi] with [hp] using [subst_inst2]
  exact a.coefficient (liftDir s) (liftDir t) hp (test.allOpen.wk.impE hi)

#print axioms prices

end Samples
end LeanProofs.IPRA.Analysis.SchurSum
