import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacterMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # Mixed moments with one positive exponent

A common multiplication table for each of the two operators transports
the character identities through arbitrary powers. Only the operator
with positive exponent needs a common initial expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open RationalArgmin (rationalEq rationalEq_congr)
open RationalCyclicAction (power commutes commute_mul commute_power)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c d e : PTm 2}
  {K x y z w u m b A B T S P Q : PTm n}

theorem mixed_moment_trace (A i j : PTm n) (pt : Γ ⊢[PRAAx] commutes T P m) :
    Γ ⊢[PRAAx] matTrace (matMul P (matMul (power A m i) (power T m (succ j)) m m m) m m m) m ≐
      matTrace (matMul T (moment A (moment T P m j) m i) m m m) m := by
  have h : Γ ⊢[PRAAx] commutes T (moment T P m j) m :=
    commute_mul (commute_power j (matEq_refl _ _ _)) pt
  refine (matTrace_mul_cyclic P _ m m).eqTrans ?_
  refine Prf.eqTrans (matTrace_congr_matEq ?_) (matTrace_mul_cyclic _ T m m)
  exact ipra_chain matEq_trans [matMul_assoc _ _ _ _ _ _ _,
    matMul_congr_right (power A m i) m m m (matEq_trans (moment_succ T P m j) h),
    matEq_symm (matMul_assoc _ _ _ _ _ _ _)]

theorem mixed_moments (i j : PTm n)
    (h : Γ ⊢[PRAAx] characters U V K P Q m b x y)
    (a : Γ ⊢[PRAAx] transition U d A K m x w) (a' : Γ ⊢[PRAAx] transition V d B K b y w)
    (t : Γ ⊢[PRAAx] transition U e T K m x u) (t' : Γ ⊢[PRAAx] transition V e S K b y u)
    (l : Γ ⊢[PRAAx] matEq T (weighted c U K z x m) m m)
    (r : Γ ⊢[PRAAx] matEq S (weighted c V K z y b) b b)
    (pt : Γ ⊢[PRAAx] commutes T P m) (qs : Γ ⊢[PRAAx] commutes S Q b) :
    Γ ⊢[PRAAx] rationalEq
      (matTrace (matMul P (matMul (power A m i) (power T m (succ j)) m m m) m m m) m)
      (matTrace (matMul Q (matMul (power B b i) (power S b (succ j)) b b b) b b b) b) := by
  have v := moment_characters i (moment_characters j h t t') a a'
  exact rationalEq_congr
    ((mixed_moment_trace A i j pt).eqTrans (matTrace_congr_matEq (matMul_congr_left _ m m m l))).eqSymm
    ((mixed_moment_trace B i j qs).eqTrans (matTrace_congr_matEq (matMul_congr_left _ b b b r))).eqSymm
    (weighted_characters c z v)

#print axioms mixed_moment_trace
#print axioms mixed_moments

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
