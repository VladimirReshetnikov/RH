import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedFamilyBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalEmbeddedSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalInvariantPairing

/-! # Mass of a subfamily at arbitrary distinct indices

An embedding selects copies without assuming an order on the
ambient family. The mass estimate is independent of the decoder
away from the selected positions. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds embeds_at subst_embeds)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalFiberSum (reads sum_of_embedding)
open RationalMatrixTraceAndProjectors (diagSumBody inst2_diagSumBody)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq)
open RationalSignedPairing (moved moved_at)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H s J N t d a : PTm n} {F R : PTm 2}

theorem mass_embedded (Y : PTm 2) (y : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pos : Γ ⊢[PRAAx] le one J) (emb : Γ ⊢[PRAAx] embeds F R J N t) :
    Γ ⊢[PRAAx] rationalLE (mass (moved F Y) G H s J (pairT t y)) (mass Y G H s N y) := by
  refine sum_of_embedding (X := diagSumBody) pos emb (mass_rows Y N y gs gp hs hp) ?_
  unfold reads
  ipra_enter [hi] with [emb] using [subst_inst2,subst_embeds,subst_cross,subst_pairT]
  have h := (embeds_at emb hi).andE₁
  refine (cross_at _ _ _ _ _ _ _ hi hi).eqTrans (Prf.eqTrans ?_ (cross_at _ _ _ _ _ _ _ h h).eqSymm)
  ipra_rw [moved_at] using [hsNormSq,subst_hsNormSq,subst_inst2]

theorem bound_embedded {Y : PTm 2} {y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pos : Γ ⊢[PRAAx] le one J) (emb : Γ ⊢[PRAAx] embeds F R J N t)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (mass Y G H s N y)) (natCode (J*a))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (mass (moved F Y) G H s J (pairT t y)))
      (natCode (J*a)) :=
  transitive (multiply_monotone _ _ _ (natCode_nonnegative d)
    (mass_embedded Y y gs gp hs hp pos emb)) bound

#print axioms mass_embedded
#print axioms bound_embedded

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
