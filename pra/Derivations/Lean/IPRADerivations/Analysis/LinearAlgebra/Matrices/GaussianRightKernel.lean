import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianAxisTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRangeKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianStableTranslations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRightKernel

/-! # Compression to a right invariant subspace

The coefficient at the identity normalizes all translated traces.
Only conjugation by the retained elements is needed for stability. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total_pos args permutation factorRank subst_factorRank)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_associative)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_refl
  multiply_rationalEq_congr)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalProjectedEnergy.Regular (pointAction pointAction_at pointAction_origin rightKernel
  subst_rightKernel rightKernel_commutes rightKernel_trace conjugateAt subst_conjugateAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c K : PTm 2} {q p d f W s g z a x y : PTm n}

def rightRange (c : PTm 2) (W s q p d f z : PTm n) :=
  let N := Simultaneous.total q p d f
  rangeKernel W (rightKernel c N (args q p d f) z) N s

ipra_subst rightRange [subst_rangeKernel,subst_rightKernel,Simultaneous.subst_total,Simultaneous.subst_args]

theorem rightRange_dimension (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rightRange c W s q p d f z)
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p d f) s) :
    Γ ⊢[PRAAx] rationalEq (natCode s)
      (multiply (natCode (Simultaneous.total q p d f)) (inst2 c zero z)) := by
  let N := Simultaneous.total q p d f
  let R := rightKernel c N (args q p d f) z
  have id := matEq_trans (matEq_of_eq (pointAction_at _ _ _ _).eqSymm) (pointAction_origin d f hq hp)
  have e := matEq_trans (matMul_congr_left R N N N id) (matMul_id_left R N N)
  exact rationalEq_congr (.eqRefl _) ((matTrace_congr_matEq e).eqSymm.eqTrans
    (rightKernel_trace c z hq hp (total_pos d f hq hp))) (rationalEq_symm (trace_of_range h gram))

theorem rightRange_trace (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rightRange c W s q p d f z)
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p d f) s)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p d f))
    (e : Γ ⊢[PRAAx] rationalEq (inst2 c g z) (multiply (inst2 c zero z) a)) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode s) a)
      (realTrace (inst2 (compressions (pointAction (permutation true))) g
        (orbitArgs q p d f W s)) s) := by
  unfold orbitArgs
  ipra_rw [compressions_at,pointAction_at] using [RationalArgmin.subst_rationalEq,
    subst_realTrace,subst_compressed]
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_symm (compression_of_range _ h))
  exact (multiply_rationalEq_congr (rightRange_dimension hq hp h gram) (rationalEq_refl _)).eqTrans
    ((multiply_associative _ _ _).eqTrans
      ((multiply_rationalEq_congr (rationalEq_refl _) e).eqSymm.eqTrans
        (rightKernel_trace c z hq hp hg).eqSymm))

def retainedConjugates (K c : PTm 2) (q p d f z x y : PTm n) :=
  let N := Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let u := args (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift x) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift y) ≐ zero) ⟶ conjugateAt c N u (Syn.shift z) (var 0))

ipra_subst retainedConjugates [Syn.shift_subst,Syn.subst_shift,Simultaneous.subst_total,
  Simultaneous.subst_args,subst_inst2,subst_factorRank,subst_conjugateAt]

theorem rightRange_stable (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rightRange c W s q p d f z)
    (inv : Γ ⊢[PRAAx] retainedConjugates K c q p d f z x y) :
    Γ ⊢[PRAAx] stableTranslations K W s q p d f x y := by
  unfold stableTranslations
  ipra_enter [hg,hx,hy] with [hq,hp,h] using [Simultaneous.subst_total,Simultaneous.subst_args,
    subst_factorRank,subst_inst2,subst_stableColumns,subst_rightRange]
  have stable := ((inv.allOpen.wk.wk.wk.impE hg).impE hx).impE hy
  ipra_rw [pointAction_at] using [subst_stableColumns]
  exact stable_of_range h (rightKernel_commutes hq hp hg stable)

#print axioms rightRange_dimension
#print axioms rightRange_trace
#print axioms rightRange_stable

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
