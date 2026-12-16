import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetDifference
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicLift


/-! # Mixed radix encoding along a chain of congruence kernels

The first component records the accumulated key. The second is the
integral column still to be reduced in the current basis. The bases
are independent of the column and computed by the row solver. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_identity integer_add integer_neg)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralAdjugate (weight subst_weight adj subst_adj)
open RationalSingleRestriction (basis subst_basis)
open RationalCyclicLift (gen coeff tail subst_gen subst_coeff subst_tail)
open RationalScalarDigit (digit subst_digit)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalCongruenceStack (change subst_change)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B X Y S T W M p q k U V D r z : PTm n}

def residue (W p M X : PTm n) := digit (coeff W p M X) (weight (basis W p M) p)

def remaining (W p M X : PTm n) :=
  let S := basis W p M
  rest (adj S p) (gen W p M) (coeff W p M X) (tail W p M X) p (weight S p)

ipra_subst residue [subst_digit,subst_coeff,subst_weight,subst_basis]
ipra_subst remaining [subst_rest,subst_adj,subst_gen,subst_coeff,subst_tail,subst_weight,subst_basis]

def lattice (W p M k : PTm n) := change (RationalCongruenceStack.state W p M k)
def test (W p k S : PTm n) := matMul (nextRow W k p) S one p p

def append (W p M x : PTm n) :=
  pairT (weight (basis W p M) p * fstT x + residue W p M (sndT x)) (remaining W p M (sndT x))

ipra_subst lattice [subst_change,RationalCongruenceStack.subst_state]
ipra_subst test [subst_matMul,subst_nextRow]
ipra_subst append [subst_pairT,subst_weight,subst_basis,subst_residue,subst_remaining]

private def body : PTm 3 :=
  let t := sndT (var 2)
  let W := fstT t
  let p := fstT (sndT t)
  let M := sndT (sndT t)
  append (test W p (var 0) (lattice W p M (var 0))) p M (var 1)

def state (W p M X k : PTm n) :=
  ap2 (rec2 (fstT (var 0)) body) k (pairT (pairT zero X) (pairT W (pairT p M)))

ipra_subst state [subst_ap2,subst_pairT]

theorem at_zero (W p M X : PTm n) :
    Γ ⊢[PRAAx] state W p M X zero ≐ pairT zero X := by
  refine (rec2_zero (fstT (var 0)) body _).eqTrans ?_
  simp only [subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact fst_pair _ _

theorem at_succ (W p M X k : PTm n) :
    Γ ⊢[PRAAx] state W p M X (succ k) ≐
      append (test W p k (lattice W p M k)) p M (state W p M X k) := by
  have h := snd_pair (Γ := Γ) (pairT zero X) (pairT W (pairT p M))
  refine (rec2_succ (fstT (var 0)) body k (pairT (pairT zero X) (pairT W (pairT p M)))).eqTrans ?_
  ipra_congr (append (test (var 0) (var 1) (var 3) (lattice (var 0) (var 1) (var 2) (var 3)))
    (var 1) (var 2) (var 4) : PTm 5)
    with [h.fstE,h.sndE.fstE,h.sndE.sndE,.eqRefl k,.eqRefl (state W p M X k)]
    using [body,state,subst_append,subst_lattice,subst_test]

theorem initial (W p M : PTm n) : Γ ⊢[PRAAx] lattice W p M zero ≐ identityMat p := by
  unfold lattice
  ipra_rw [RationalCongruenceStack.at_zero] using [subst_change]
  exact fst_pair _ _

theorem next (W p M k : PTm n) :
    Γ ⊢[PRAAx] lattice W p M (succ k) ≐
      matMul (lattice W p M k) (basis (test W p k (lattice W p M k)) p M) p p p := by
  unfold lattice
  ipra_rw [RationalCongruenceStack.at_succ] using [subst_change]
  exact fst_pair _ _

#print axioms at_zero
#print axioms at_succ
#print axioms initial
#print axioms next

end LeanProofs.IPRA.Analysis.RationalCosetCode
