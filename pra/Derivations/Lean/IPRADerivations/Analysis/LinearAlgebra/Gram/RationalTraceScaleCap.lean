import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairInput
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSingleBlockValue

/-! # Pricing a lifted side with a scaled minor

The test sizes use the unscaled minor. The minor of the integral cut
may include a factor whose square is covered by the trace discriminant. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (matAdd)
open RationalIntegralBlocks (integerRect)
open RationalLevelColumns (lifts)
open RationalMatrixAlgebra (matMul matEq)
open RationalSelectedTests (forms values)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H h N c d L : PTm n}

theorem price_of_scale (s : TracePair n) (x : Side n)
    (reg : Γ ⊢[PRAAx] s.regular H h) (sz : Γ ⊢[PRAAx] s.sizes h N c d)
    (hd : Γ ⊢[PRAAx] le one d)
    (ir : Γ ⊢[PRAAx] integerRect x.entries (two*h) x.cut.q)
    (vals : Γ ⊢[PRAAx] matEq (values H (s.tests h) x.cut.extra (s.v*h) (two*h) x.cut.q)
      x.entries (two*h) x.cut.q)
    (scaled : Γ ⊢[PRAAx] x.cut.minor ≐ d*L)
    (bound : Γ ⊢[PRAAx] le (pw L two) (pw (s.discriminant h) s.v)) :
    Γ ⊢[PRAAx] s.priced x H h N c d := by
  refine .andI reg (.andI sz (.andI hd (.andI ir (.andI vals ?_))))
  ipra_rw [scaled]
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_right (pw d two) bound)

theorem price_computeSide (s : TracePair n) (z : CutData n) (U V J W G Y j : PTm n)
    {A B C D X Z F R K M a m k : PTm n}
    (reg : Γ ⊢[PRAAx] s.regular H h) (sz : Γ ⊢[PRAAx] s.sizes h N c d)
    (hd : Γ ⊢[PRAAx] le one d)
    (scaled : Γ ⊢[PRAAx] z.minor ≐ d*L)
    (bound : Γ ⊢[PRAAx] le (pw L two) (pw (s.discriminant h) s.v)) :
    let b := s.v*h
    let e := two*h
    let E := s.tests h
    (Γ ⊢[PRAAx] integerRect X m b) → (Γ ⊢[PRAAx] integerRect Z k b) →
    (Γ ⊢[PRAAx] le one M) →
    (Γ ⊢[PRAAx] lifts A B C D F X Z a b m k b) →
    (Γ ⊢[PRAAx] integerRect R e (m+k)) →
    (Γ ⊢[PRAAx] matEq (matMul (forms H E b e) (hcatMat C D b m k) e b (m+k))
      (matAdd R (matMul K (hcatMat A B a m k) e a (m+k)) e (m+k)) e (m+k)) →
    (Γ ⊢[PRAAx] s.priced (z.computeSide H U V A C X Z J F R E W G Y a b m k M e j)
      H h N c d) := by
  intro b e E ix iz hm src ir eq
  have entries := z.side_entries H U V J E W G Y j ix iz hm src ir eq
  exact s.price_of_scale _ reg sz hd entries.andE₁ entries.andE₂ scaled bound

#print axioms price_of_scale
#print axioms price_computeSide

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
