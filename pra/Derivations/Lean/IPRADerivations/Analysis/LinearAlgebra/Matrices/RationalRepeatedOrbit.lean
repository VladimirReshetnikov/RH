import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitWeights
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceError
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityTensorBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Core.EvalTactics

/-! # Repeating the source and target of a rational matrix orbit

Tensoring with the identity repeats each copy of the orbit at the same
group index. The squared Hilbert–Schmidt norm scales by the multiplicity,
so the single-sum test scales by its square when the rank also scales.
The order of the group and the error parameter stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 170000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative natCode_multiply natCode_congr)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArithmetic (multiply multiply_monotone subst_multiply)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalEq subst_rationalLE)
open RationalNaturalProducts (multiply_shuffle multiply_interchange)
open RationalDivision (reciprocal subst_reciprocal rationalEq_of_eq)
open RationalFiniteSum (sum_ext termwiseEq subst_term)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_id metricAdjoint_eq_of_self_adjoint)
open RationalMetricTraceInequalities (rectMetricAdjoint hsNormSq hsInner_congr_matEq selfAdjoint_id)
open RationalIdentityMetric (sym pivots)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalKroneckerProduct (matKron subst_matKron symmetric_matKron matKron_congr_matEq
  matMul_congr_matEq rectMetricAdjoint_matKron hsNormSq_matKron product_id_right)
open RationalPositiveDefiniteEquivalence (positivePivots_matKron)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Numerical form of the orbit test, allowing another formula for the sum. -/
def sumBound (X N s v b : PTm n) :=
  rationalLE (multiply (natCode (v * pw b (num 4))) (multiply (reciprocal (natCode N)) X))
    (natCode ((pw b (num 4) + num 9) * s * s))

ipra_subst sumBound [subst_rationalLE,subst_multiply,subst_natCode,subst_reciprocal,subst_ap2]

theorem sumBound_scaled {X Y N s v b t : PTm n}
    (eq : Γ ⊢[PRAAx] Y ≐ multiply (natCode t) X)
    (h : Γ ⊢[PRAAx] sumBound X N s v b) :
    Γ ⊢[PRAAx] sumBound Y N (s*t) (v*t) b := by
  let R := reciprocal (natCode N)
  let a := v * pw b (num 4)
  have l := (multiply_congr (natCode_multiply (Γ := Γ) t t).eqSymm
    (.eqRefl (multiply (natCode a) (multiply R X)))).eqTrans
      (multiply_shuffle _ _ _ _)
  refine rationalLE_congr (l.eqTrans (multiply_congr ?_ ?_))
    ((natCode_multiply _ _).eqTrans (natCode_congr (by ipra_ring)))
    (multiply_monotone _ _ _ (natCode_nonnegative (t*t)) h)
  · exact (natCode_multiply _ _).eqTrans (natCode_congr (by unfold a; ipra_ring))
  · exact (multiply_interchange _ _ _).eqTrans (multiply_congr (.eqRefl _) eq.eqSymm)

theorem singleBound_of_repetition {U V : PTm 2} {G H A G' H' A' N m s v b y y' t : PTm n}
    (eq : Γ ⊢[PRAAx] orbitSum V G' H' A' N (m*t) (s*t) y' ≐
      multiply (natCode t) (orbitSum U G H A N m s y))
    (h : Γ ⊢[PRAAx] singleBound U G H A N m s v b y) :
    Γ ⊢[PRAAx] singleBound V G' H' A' N (m*t) (s*t) (v*t) b y' :=
  sumBound_scaled eq h

def repeatData (m t y : PTm n) := pairT (pairT m t) y

ipra_subst repeatData

def repeatAction (U : PTm 2) : PTm 2 :=
  let m := fstT (fstT (var 1))
  let t := sndT (fstT (var 1))
  matKron (inst2 U (var 0) (sndT (var 1))) (identityMat t) m m t t

theorem repeatAction_at (U : PTm 2) (m t y g : PTm n) :
    Γ ⊢[PRAAx] inst2 (repeatAction U) g (repeatData m t y) ≐
      matKron (inst2 U g y) (identityMat t) m m t t := by
  change Γ ⊢[PRAAx] Syn.subst ![g,repeatData m t y] (repeatAction U) ≐ _
  simp only [repeatAction,subst_matKron,subst_identityMat,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [repeatData,subst_matKron,subst_inst2,subst_identityMat]

theorem orbit_term_tensor_right (U : PTm 2) (A y g t : PTm n) {G H m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let I := identityMat t
    Γ ⊢[PRAAx] inst2 (orbitTerm (repeatAction U)) g
      (orbitData (matKron G I m m t t) (matKron H I s s t t) (matKron A I m s t t)
        (m*t) (s*t) (repeatData m t y)) ≐
      multiply (natCode t) (inst2 (orbitTerm U) g (orbitData G H A m s y)) := by
  intro I
  let W := matMul (inst2 U g y) A m m s
  let Z := matMul (rectMetricAdjoint G H A m s) W s m s
  have hn := symmetric_positive_nonzero H s hs hp
  have it := sym (Γ := Γ) t
  have ip := pivots (Γ := Γ) t
  have nz := symmetric_positive_nonzero I t it ip
  have adj := matEq_trans (rectMetricAdjoint_matKron G I H I A I m s t t hn nz)
    (matKron_congr_matEq (matEq_refl _ _ _)
      (metricAdjoint_eq_of_self_adjoint I I t nz (selfAdjoint_id I t)))
  have w := matEq_trans (matMul_congr_left (matKron A I m s t t) (m*t) (m*t) (s*t)
    (matEq_of_eq (repeatAction_at (Γ := Γ) U m t y g))) (product_id_right _ _ _ _ _ _)
  have z := matEq_trans (matMul_congr_matEq adj w) (product_id_right _ _ _ _ _ _)
  have id : Γ ⊢[PRAAx] hsNormSq I I I t t ≐ natCode t :=
    (identity_pairing I it ip).eqTrans (matTrace_id t)
  refine (orbit_term (repeatAction U) _ _ g (symmetric_matKron _ _ _ _ gs it)
    (positivePivots_matKron _ _ _ _ gs gp it ip) (symmetric_matKron _ _ _ _ hs it)
    (positivePivots_matKron _ _ _ _ hs hp it ip)).eqTrans ?_
  refine (hsInner_congr_matEq z z).eqTrans ((hsNormSq_matKron H I H I Z I s s t t hn nz).eqTrans ?_)
  exact (multiply_commutative _ _).eqTrans
    (multiply_congr id (orbit_term U A y g gs gp hs hp).eqSymm)

theorem orbitSum_tensor_right (U : PTm 2) (A N y t : PTm n) {G H m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let I := identityMat t
    Γ ⊢[PRAAx] orbitSum (repeatAction U) (matKron G I m m t t) (matKron H I s s t t)
      (matKron A I m s t t) N (m*t) (s*t) (repeatData m t y) ≐
      multiply (natCode t) (orbitSum U G H A N m s y) := by
  dsimp only
  refine (sum_ext (orbitTerm (repeatAction U)) (scaledBody (orbitTerm U)) N _
    (pairT (natCode t) (orbitData G H A m s y)) ?_).eqTrans
    (sum_homogeneous _ _ _ _)
  unfold termwiseEq
  ipra_enter [_hg] with [gs,gp,hs,hp] using [subst_symmetric,subst_positivePivots,subst_orbitData,
    subst_rationalEq,subst_term,subst_matKron,subst_pairT,subst_repeatData,subst_natCode,subst_identityMat]
  have e := orbit_term_tensor_right U (Syn.shift A) (Syn.shift y) (var 0) (Syn.shift t) gs gp hs hp
  exact rationalEq_of_eq (e.eqTrans (scaled_term (orbitTerm U) (var 0) (natCode (Syn.shift t)) _).eqSymm)

theorem singleBound_tensor_right (t : PTm n) {U : PTm 2} {G H A N m s v b y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] singleBound U G H A N m s v b y) :
    let I := identityMat t
    Γ ⊢[PRAAx] singleBound (repeatAction U) (matKron G I m m t t) (matKron H I s s t t)
      (matKron A I m s t t) N (m*t) (s*t) (v*t) b (repeatData m t y) :=
  singleBound_of_repetition (orbitSum_tensor_right U A N y t gs gp hs hp) h

#print axioms singleBound_of_repetition
#print axioms singleBound_tensor_right

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
