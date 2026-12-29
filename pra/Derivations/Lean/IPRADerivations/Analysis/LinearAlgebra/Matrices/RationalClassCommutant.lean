import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassRefinementTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionAverage

/-! # Reading a commuting operator on classes

The average fixes every class indicator. If O commutes with the
translations, the average also fixes the images of these indicators
under O. Hence the coarse operator can be read at representatives
directly, with no separate intertwining hypothesis on O. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {N m d x V O : PTm n}

theorem averageReader_commutant (S : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (fix : Γ ⊢[PRAAx] fixesColumns U N x V m d)
    (op : Γ ⊢[PRAAx] preserves U O N m x) :
    Γ ⊢[PRAAx] matEq (matMul (averageReader U N x S m d) (matMul O V m m d) d m d)
      (matMul S (matMul O V m m d) d m d) d d := by
  unfold averageReader
  ipra_mat_mul [matEq_symm (commute_average op),fixedColumns_avg hn fix]

#print axioms averageReader_commutant

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal)
open RationalFiniteSum (sum)
open RationalMatrixAlgebra
open RationalMatrixAverages (test testBody testData)
open RationalProjectedEnergy (leftAction preserves averageReader_commutant)
open RationalProjectedEnergy.Regular (pointAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P p p' q a f g : PTm 2}
  {N x y m d w u z O : PTm n}

theorem class_trace_of_commutant (hn : Γ ⊢[PRAAx] le one N)
    (stay : Γ ⊢[PRAAx] preservesClasses P q N m x w)
    (reach : Γ ⊢[PRAAx] reachesClasses P q a N m x w)
    (act : Γ ⊢[PRAAx] leftAction (pointAction P) p p' N m (pairT m x) y)
    (h : Γ ⊢[PRAAx] quotientMaps q f g m d w u z)
    (op : Γ ⊢[PRAAx] preserves (pointAction P) O N m (pairT m x)) :
    Γ ⊢[PRAAx] test (rows g d d z)
      (matMul (rows a d m w) (matMul O (rows q m d w) m m d) d m d) d ≐
      multiply (reciprocal (natCode N))
        (sum (testBody (pointAction P)) N (testData (matMul O (rows f m m u) m m m) m (pairT m x))) :=
  class_trace_of_compression reach act h (averageReader_commutant _ hn (class_fixedColumns d stay) op)

#print axioms class_trace_of_commutant

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
