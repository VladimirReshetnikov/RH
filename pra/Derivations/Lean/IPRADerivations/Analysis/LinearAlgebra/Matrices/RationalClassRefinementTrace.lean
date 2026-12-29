import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassRepresentatives
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRefinementTrace

/-! # A trace on classes as an average over fibre translations

Pull back along q and read at representatives a. The fine transition
f descends to g. If all translations preserve q and can reach a
representative in each fibre, the coarse trace is a single finite
average of fine traces. No list of all points in a fibre is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 22400

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra


open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal)
open RationalFiniteSum (sum)
open RationalMatrixAlgebra
open RationalMatrixAverages (test testBody testData)
open RationalProjectedEnergy (leftAction averageReader refinement_trace averageReader_left)
open RationalProjectedEnergy.Regular (pointAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P p p' q a f g : PTm 2}
  {N x y m d w u z O B : PTm n}

theorem class_trace_of_compression
    (reach : Γ ⊢[PRAAx] reachesClasses P q a N m x w)
    (act : Γ ⊢[PRAAx] leftAction (pointAction P) p p' N m (pairT m x) y)
    (h : Γ ⊢[PRAAx] quotientMaps q f g m d w u z)
    (lo : let L := averageReader (pointAction P) N (pairT m x) (rows a d m w) m d
      Γ ⊢[PRAAx] matEq (matMul L (matMul O (rows q m d w) m m d) d m d) B d d) :
    Γ ⊢[PRAAx] test (rows g d d z) B d ≐ multiply (reciprocal (natCode N))
      (sum (testBody (pointAction P)) N (testData (matMul O (rows f m m u) m m m) m (pairT m x))) := by
  have b : Γ ⊢[PRAAx] classBounded q m d w := by
    unfold classBounded
    ipra_enter [hr] with [h] using [subst_quotientMaps,subst_inst2]
    exact (quotientMaps_at h hr).andE₁
  exact refinement_trace act (class_orbitRepresentatives b reach) (rows_quotient_intertwine h) lo

theorem class_refinement_trace (hn : Γ ⊢[PRAAx] le one N)
    (sec : Γ ⊢[PRAAx] embeds a q d m w)
    (stay : Γ ⊢[PRAAx] preservesClasses P q N m x w)
    (reach : Γ ⊢[PRAAx] reachesClasses P q a N m x w)
    (act : Γ ⊢[PRAAx] leftAction (pointAction P) p p' N m (pairT m x) y)
    (h : Γ ⊢[PRAAx] quotientMaps q f g m d w u z)
    (ov : let V := rows q m d w
      Γ ⊢[PRAAx] matEq (matMul O V m m d) (matMul V B m d d) m d) :
    Γ ⊢[PRAAx] test (rows g d d z) B d ≐ multiply (reciprocal (natCode N))
      (sum (testBody (pointAction P)) N (testData (matMul O (rows f m m u) m m m) m (pairT m x))) := by
  refine class_trace_of_compression reach act h ?_
  have lv := averageReader_left hn (rows_section sec) (class_fixedColumns d stay)
  exact matEq_trans (matMul_congr_right _ d m d ov) (matMul_inverse_pair_left B d lv)

#print axioms class_trace_of_compression
#print axioms class_refinement_trace

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
