import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquaredDefect

/-! # Sampling with errors in the translations and the isometries

The comparison family W plays the role of rotations of A. Its norm
may be smaller than the target norm, at a cost measured by R. A
matrix family D records the differences between W and the actual
sampled rows. Both costs are summed over just the sampled indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr add_congr)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalFiniteSum (sum term)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (diagSumBody inst2_diagSumBody matSub subst_matSub)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq hsNormSq_congr_matEq
  hsNormSq_via_approximation hsNormSq_via_defect)
open RationalSignedPairing (moved)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y R X F W D : PTm 2}
variable {G H M A s N J y r x α w d i : PTm n}

def discrepancies (W Y D : PTm 2) (s J w y d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ matEq (inst2 D (var 0) (Syn.shift d))
    (matSub (inst2 W (var 0) (Syn.shift w)) (inst2 Y (var 0) (Syn.shift y))
      (Syn.shift s) (Syn.shift s)) (Syn.shift s) (Syn.shift s))

def distorted (W R : PTm 2) (G H A s J w r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    rationalLE (hsNormSq (Syn.shift G) (Syn.shift H) (Syn.shift A) (Syn.shift s) (Syn.shift s))
      (add (hsNormSq (Syn.shift G) (Syn.shift H) (inst2 W (var 0) (Syn.shift w))
        (Syn.shift s) (Syn.shift s)) (multiply (natCode two) (inst2 R (var 0) (Syn.shift r)))))

ipra_subst discrepancies [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matSub,subst_inst2]
ipra_subst distorted [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_hsNormSq,subst_multiply,
  subst_add,subst_natCode,subst_inst2]

theorem discrepancies_at (h : Γ ⊢[PRAAx] discrepancies W Y D s J w y d)
    (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] matEq (inst2 D i d) (matSub (inst2 W i w) (inst2 Y i y) s s) s s := by
  ipra_elim h at i with [hi] using [discrepancies,subst_matEq,subst_inst2,subst_matSub]

theorem distorted_at (h : Γ ⊢[PRAAx] distorted W R G H A s J w r) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G H A s s)
      (add (hsNormSq G H (inst2 W i w) s s) (multiply (natCode two) (inst2 R i r))) := by
  ipra_elim h at i with [hi] using [distorted,subst_rationalLE,subst_hsNormSq,subst_multiply,subst_add,
    subst_inst2,subst_natCode]

private theorem entry_discrepancy (G H : PTm n) (h : Γ ⊢[PRAAx] discrepancies W Y D s J w y d)
    (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] term diagSumBody i (cross D D G H s J d d) ≐
      hsNormSq G H (matSub (inst2 W i w) (inst2 Y i y) s s) s s := by
  simp only [term,inst2_diagSumBody]
  exact (cross_at _ _ _ _ _ _ _ hi hi).eqTrans (hsNormSq_congr_matEq (discrepancies_at h hi))

theorem averageLower_of_repeated
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (rot : Γ ⊢[PRAAx] repeated W G H A s J w)
    (dif : Γ ⊢[PRAAx] discrepancies W (moved F (output X)) D s J w (pairT α (parameters M N s x)) d) :
    Γ ⊢[PRAAx] averageLower X F G H M A s N J x α two (mass D G H s J d) := by
  refine averageLower_of_rows (R := diagSumBody) (r := cross D D G H s J d d) ?_
  unfold rowLower
  ipra_enter [hi] with [gs,gp,hs,hp,rot,dif] using [subst_repeated,subst_discrepancies,subst_cross,
    subst_rationalLE,subst_hsNormSq,subst_multiply,subst_add,subst_natCode,subst_inst2,subst_parameters,
    subst_symmetric,subst_positivePivots]
  ipra_scope i sh Δ shifting [G,H]
  have e := entry_discrepancy G' H' dif hi
  simp only [term,inst2_diagSumBody] at e
  refine rationalLE_congr (repeated_at rot hi).eqSymm
    (multiply_congr (.eqRefl _) (add_congr (.eqRefl _) e.eqSymm)) ?_
  exact hsNormSq_via_defect _ _ gs gp hs hp

theorem averageLower_of_distortion
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (rot : Γ ⊢[PRAAx] distorted W R G H A s J w r)
    (dif : Γ ⊢[PRAAx] discrepancies W (moved F (output X)) D s J w (pairT α (parameters M N s x)) d) :
    Γ ⊢[PRAAx] averageLower X F G H M A s N J x α two (add (mass D G H s J d) (sum R J r)) := by
  let z := cross D D G H s J d d
  have eq := sum_additive (Γ := Γ) diagSumBody R J z r
  refine rationalLE_congr (.eqRefl _) (multiply_congr (.eqRefl _) (add_congr (.eqRefl _) eq))
    (averageLower_of_rows (R := addedBody diagSumBody R) (r := pairT z r) ?_)
  unfold rowLower z
  ipra_enter [hi] with [gs,gp,hs,hp,rot,dif] using [subst_distorted,subst_discrepancies,subst_cross,
    subst_rationalLE,subst_hsNormSq,subst_multiply,subst_add,subst_natCode,subst_inst2,subst_parameters,
    subst_symmetric,subst_positivePivots]
  ipra_scope i sh Δ shifting [G,H,r]
  have e := ((added_term diagSumBody R i _ r').eqTrans
    (add_congr (entry_discrepancy G' H' dif hi) (.eqRefl _))).eqSymm
  refine rationalLE_congr (.eqRefl _) (multiply_congr (.eqRefl _) (add_congr (.eqRefl _) e)) ?_
  exact hsNormSq_via_approximation _ gs gp hs hp (distorted_at rot hi)

#print axioms averageLower_of_repeated
#print axioms averageLower_of_distortion

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
