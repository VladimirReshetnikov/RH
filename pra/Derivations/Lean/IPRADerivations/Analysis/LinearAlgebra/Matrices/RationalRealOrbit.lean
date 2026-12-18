import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRealification
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepeatedOrbit

/-! # The orbit test for a complex map in real coordinates

For A = X + iY and a real action U, the sum before doubling uses
the real and imaginary parts of A* U A. The doubled test has the
same group order, rank fraction and error parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalRealification

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (add subst_add multiply)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum sum_ext termwiseEq subst_term)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq hsInner_congr_matEq)
open RationalIdentityMetric (sym pivots)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalKroneckerProduct (matKron subst_matKron symmetric_matKron)
open RationalPositiveDefiniteEquivalence (positivePivots_matKron)
open RationalProjectedEnergy (repeatAction repeatData repeatAction_at subst_repeatData
  orbitData subst_orbitData orbitTerm orbit_term orbitSum singleBound sumBound sumBound_scaled)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def compression (G H X Y U m s : PTm n) :=
  let V := matMul U X m m s
  let W := matMul U Y m m s
  add (hsNormSq H H (realPart G H X Y V W m s s) s s)
    (hsNormSq H H (imagPart G H X Y V W m s s) s s)

def complexData (G H X Y m s y : PTm n) :=
  pairT (pairT (pairT G H) (pairT X Y)) (pairT (pairT m s) y)

def complexBody (U : PTm 2) : PTm 2 :=
  let gh := fstT (fstT (var 1))
  let xy := sndT (fstT (var 1))
  let ms := fstT (sndT (var 1))
  compression (fstT gh) (sndT gh) (fstT xy) (sndT xy)
    (inst2 U (var 0) (sndT (sndT (var 1)))) (fstT ms) (sndT ms)

def complexSum (U : PTm 2) (G H X Y N m s y : PTm n) :=
  sum (complexBody U) N (complexData G H X Y m s y)

ipra_subst compression [subst_add,subst_hsNormSq,subst_realPart,subst_imagPart,subst_matMul]
ipra_subst complexData
ipra_subst complexSum [subst_sum,subst_complexData]

theorem complexBody_at (U : PTm 2) (G H X Y m s y g : PTm n) :
    Γ ⊢[PRAAx] inst2 (complexBody U) g (complexData G H X Y m s y) ≐
      compression G H X Y (inst2 U g y) m s := by
  change Γ ⊢[PRAAx] Syn.subst ![g,complexData G H X Y m s y] (complexBody U) ≐ _
  simp only [complexBody,subst_compression,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [complexData,subst_compression,subst_inst2]

theorem orbit_term_realify (U : PTm 2) (X Y y g : PTm n) {G H m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let I := identityMat (two : PTm n)
    Γ ⊢[PRAAx] inst2 (orbitTerm (repeatAction U)) g
      (orbitData (matKron G I m m two two) (matKron H I s s two two)
        (realify X Y m s) (m*two) (s*two) (repeatData m two y)) ≐
      multiply (natCode two) (compression G H X Y (inst2 U g y) m s) := by
  intro I
  let V := matMul (inst2 U g y) X m m s
  let W := matMul (inst2 U g y) Y m m s
  have it := sym (Γ := Γ) two
  have ip := pivots (Γ := Γ) two
  have action := matEq_trans (matMul_congr_left (realify X Y m s) (m*two) (m*two) (s*two)
    (matEq_of_eq (repeatAction_at (Γ := Γ) U m two y g))) (real_action _ _ _ _ _ _)
  have prod := matEq_trans (matMul_congr_right _ _ _ _ action) (adjoint_product G X Y V W m s hs hp)
  refine (orbit_term (repeatAction U) _ _ g (symmetric_matKron _ _ _ _ gs it)
    (positivePivots_matKron _ _ _ _ gs gp it ip) (symmetric_matKron _ _ _ _ hs it)
    (positivePivots_matKron _ _ _ _ hs hp it ip)).eqTrans ?_
  exact (hsInner_congr_matEq prod prod).eqTrans (hsNormSq_realify H _ _ s hs hp)

theorem orbitSum_realify (U : PTm 2) (X Y N y : PTm n) {G H m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let I := identityMat (two : PTm n)
    Γ ⊢[PRAAx] orbitSum (repeatAction U) (matKron G I m m two two) (matKron H I s s two two)
      (realify X Y m s) N (m*two) (s*two) (repeatData m two y) ≐
      multiply (natCode two) (complexSum U G H X Y N m s y) := by
  dsimp only
  refine (sum_ext (orbitTerm (repeatAction U)) (scaledBody (complexBody U)) N _
    (pairT (natCode two) (complexData G H X Y m s y)) ?_).eqTrans (sum_homogeneous _ _ _ _)
  unfold termwiseEq
  ipra_enter [_hg] with [gs,gp,hs,hp] using [subst_symmetric,subst_positivePivots,subst_orbitData,
    subst_rationalEq,subst_term,subst_matKron,subst_pairT,subst_repeatData,subst_natCode,
    subst_identityMat,subst_realify,subst_complexData]
  ipra_scope g sh _
  have e := orbit_term_realify U (sh X) (sh Y) (sh y) g gs gp hs hp
  refine rationalEq_of_eq (e.eqTrans ?_)
  exact (RationalAlgebra.multiply_congr (.eqRefl _)
    (complexBody_at U (sh G) (sh H) (sh X) (sh Y) (sh m) (sh s) (sh y) g).eqSymm).eqTrans
      (scaled_term (complexBody U) g (natCode two) _).eqSymm

theorem singleBound_realify {U : PTm 2} {G H X Y N m s v b y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] sumBound (complexSum U G H X Y N m s y) N s v b) :
    let I := identityMat (two : PTm n)
    Γ ⊢[PRAAx] singleBound (repeatAction U) (matKron G I m m two two) (matKron H I s s two two)
      (realify X Y m s) N (m*two) (s*two) (v*two) b (repeatData m two y) :=
  sumBound_scaled (orbitSum_realify U X Y N y gs gp hs hp) h

#print axioms complexBody_at
#print axioms orbitSum_realify
#print axioms singleBound_realify

end LeanProofs.IPRA.Analysis.RationalRealification
