import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDisjointCharts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualSquareZero
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChangeMarking

/-! # Skew adjointness in a pair of charts

The two chart inclusions identify with the dual retractions modulo
the given prime power. Applying a matrix in one chart and its negative
transpose in the other gives a skew action at the same precision. Only
the retractions and the matrix being inserted need to be integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalMatrixTranspose (integralRect_transpose transpose_matMul transpose_transpose)
open RationalMatrixValuation (modAt congrAt transAt symmAt addAt leftAt rightAt transposeAt)
open RationalRadicalConjugacy (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k G B C F D Y m b : PTm n}

theorem embed_dual_at (hp : Γ ⊢[PRAAx] prime p)
    (ic : Γ ⊢[PRAAx] integralRect p C b m) (iD : Γ ⊢[PRAAx] integralRect p D b m)
    (iy : Γ ⊢[PRAAx] integralRect p Y b b)
    (gf : Γ ⊢[PRAAx] modAt p k (matMul G F m m b) (transpose C b m) m b)
    (bg : Γ ⊢[PRAAx] modAt p k (matMul (transpose B m b) G b m m) D b m) :
    Γ ⊢[PRAAx] modAt p k (matMul (dualMove (embed B C Y m b b) m) G m m m)
      (matMul G (embed F D (dualMove Y b) m b b) m m m) m m := by
  have iz := dualMove_integral hp iy
  have l := leftAt hp (integralRect_transpose _ _ _ _ ic) (leftAt hp iz bg)
  have r := rightAt hp gf (integralRect_matMul _ _ _ _ _ _ hp iz iD)
  refine congrAt hp (transAt hp l (symmAt hp r)) ?_ ?_ <;> unfold dualMove embed <;> ipra_mat_expr

theorem paired_chart_skew (hp : Γ ⊢[PRAAx] prime p)
    (ic : Γ ⊢[PRAAx] integralRect p C b m) (iD : Γ ⊢[PRAAx] integralRect p D b m)
    (iy : Γ ⊢[PRAAx] integralRect p Y b b)
    (gb : Γ ⊢[PRAAx] modAt p k (matMul G B m m b) (transpose D b m) m b)
    (gf : Γ ⊢[PRAAx] modAt p k (matMul G F m m b) (transpose C b m) m b)
    (bg : Γ ⊢[PRAAx] modAt p k (matMul (transpose B m b) G b m m) D b m)
    (fg : Γ ⊢[PRAAx] modAt p k (matMul (transpose F m b) G b m m) C b m) :
    let X := chartSum B C F D Y (dualMove Y b) m b b
    Γ ⊢[PRAAx] modAt p k (matMul (dualMove X m) G m m m) (matMul G X m m m) m m := by
  have l := embed_dual_at hp ic iD iy gf bg
  have r := embed_dual_at hp iD ic (dualMove_integral hp iy) gb fg
  dsimp only [chartSum]
  refine congrAt hp (addAt hp l r) ?_ ?_ <;> unfold dualMove embed <;> ipra_mat_expr

private theorem reverse_pairing (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] matEq (transpose G m m) G m m)
    (gb : Γ ⊢[PRAAx] modAt p k (matMul G B m m b) (transpose D b m) m b) :
    Γ ⊢[PRAAx] modAt p k (matMul (transpose B m b) G b m m) D b m :=
  congrAt hp (transposeAt hp gb) (matEq_symm (matEq_trans (transpose_matMul _ _ _ _ _)
    (matEq_matMul (matEq_refl _ _ _) sym))) (transpose_transpose _ _ _)

theorem paired_chart_skew_symmetric (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] matEq (transpose G m m) G m m)
    (ic : Γ ⊢[PRAAx] integralRect p C b m) (iD : Γ ⊢[PRAAx] integralRect p D b m)
    (iy : Γ ⊢[PRAAx] integralRect p Y b b)
    (gb : Γ ⊢[PRAAx] modAt p k (matMul G B m m b) (transpose D b m) m b)
    (gf : Γ ⊢[PRAAx] modAt p k (matMul G F m m b) (transpose C b m) m b) :
    let X := chartSum B C F D Y (dualMove Y b) m b b
    Γ ⊢[PRAAx] modAt p k (matMul (dualMove X m) G m m m) (matMul G X m m m) m m :=
  paired_chart_skew hp ic iD iy gb gf (reverse_pairing hp sym gb) (reverse_pairing hp sym gf)

#print axioms embed_dual_at
#print axioms paired_chart_skew
#print axioms paired_chart_skew_symmetric

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
