import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaResidueClasses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCoefficientPhaseTransfer

/-! Aligned native primitive theta sums with the original character
coefficient outside each of the shifted finite Gaussian sums. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveClassFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply sum_congr_bounded)
open GaussianRationalFubini (column columnFirst column_sum_at column_entry)
open GaussianRationalHorner (qzero qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open RetainedPrimitivePacket (conductor primitiveOrdinal induces selected_induces)
open GeneratedExponentTables (count)
open TwistThetaCandidateReadback (primeThetaBody)
open TwistThetaCharacterAmplitudes (characterData subst_characterData rawCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData)
open TwistThetaGaussianParityVariation renaming sample → gaussianWeight, subst_sample → subst_gaussianWeight
open TwistThetaOriginalCoefficients (originalBody originalData subst_originalData)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist native_twist_period native_theta_row
  native_twist_zero latticeBody lattice_at finite_sum_by_class)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def kernelAt (N t : PTm n) : PTm n :=
  let u := fstT t
  let clocks := fstT (sndT t)
  gaussianWeight (N*fstT u) (sndT u) (fstT clocks) (sndT (sndT (sndT t))) (sndT clocks)

ipra_subst kernelAt [subst_gaussianWeight]

def kernelBody : PTm 2 :=
  let input := var 1
  kernelAt (fstT input*var 0+succ (fstT (sndT input))) (sndT (sndT input))

def kernelSum (P a K U V j p z : PTm n) : PTm n :=
  sum kernelBody K (pairT P (pairT a (originalData U V j p zero z)))

private theorem kernel_at (P a b U V j p z : PTm n) :
    Γ ⊢[PRAAx] inst2 kernelBody b (pairT P (pairT a (originalData U V j p zero z))) ≐
      gaussianWeight ((P*b+succ a)*U) V j z p := by
  let x := pairT P (pairT a (originalData U V j p zero z))
  let t := sndT (sndT x)
  let u := fstT t
  let clocks := fstT (sndT t)
  have hP : Γ ⊢[PRAAx] fstT x ≐ P := by ipra_pair_simp using [x]
  have ha : Γ ⊢[PRAAx] fstT (sndT x) ≐ a := by ipra_pair_simp using [x]
  have hU : Γ ⊢[PRAAx] fstT u ≐ U := by ipra_pair_simp using [u, t, x, originalData]
  have hV : Γ ⊢[PRAAx] sndT u ≐ V := by ipra_pair_simp using [u, t, x, originalData]
  have hj : Γ ⊢[PRAAx] fstT clocks ≐ j := by ipra_pair_simp using [clocks, t, x, originalData]
  have hp : Γ ⊢[PRAAx] sndT clocks ≐ p := by ipra_pair_simp using [clocks, t, x, originalData]
  have hz : Γ ⊢[PRAAx] sndT (sndT (sndT t)) ≐ z := by ipra_pair_simp using [t, x, originalData]
  change Γ ⊢[PRAAx] inst2 kernelBody b x ≐ _
  simp only [kernelBody, inst2, kernelAt, subst_gaussianWeight, subst_fstT, subst_sndT, PTm.subst_mul,
    PTm.subst_add, PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (gaussianWeight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [congrMul (congrAdd (congrMul hP (.eqRefl b)) (congrSucc ha)) hU, hV, hj, hz, hp]


def classData (q o d c K U V j p z : PTm n) : PTm n :=
  pairT K (pairT (pairT (pairT q o) (pairT d c)) (originalData U V j p zero z))

ipra_subst classData

def classBody : PTm 2 :=
  let x := var 1
  let coefs := fstT (sndT x)
  let q := fstT (fstT coefs)
  let o := sndT (fstT coefs)
  let d := fstT (sndT coefs)
  let c := sndT (sndT coefs)
  let a := var 0
  qmul (nativeTwist q o d c (succ a)) (sum kernelBody (fstT x) (pairT (q*d) (pairT a (sndT (sndT x)))))

theorem class_at (q o d c K a U V j p z : PTm n) :
    Γ ⊢[PRAAx] inst2 classBody a (classData q o d c K U V j p z) ≐
      qmul (nativeTwist q o d c (succ a)) (kernelSum (q*d) a K U V j p z) := by
  let x := classData q o d c K U V j p z
  let b := fstT (sndT x)
  let q' := fstT (fstT b)
  let o' := sndT (fstT b)
  let d' := fstT (sndT b)
  let c' := sndT (sndT b)
  have hq : Γ ⊢[PRAAx] q' ≐ q := by ipra_pair_simp using [q', b, x, classData]
  have ho : Γ ⊢[PRAAx] o' ≐ o := by ipra_pair_simp using [o', b, x, classData]
  have hd : Γ ⊢[PRAAx] d' ≐ d := by ipra_pair_simp using [d', b, x, classData]
  have hc : Γ ⊢[PRAAx] c' ≐ c := by ipra_pair_simp using [c', b, x, classData]
  have hK : Γ ⊢[PRAAx] fstT x ≐ K := by ipra_pair_simp using [x, classData]
  have clocks : Γ ⊢[PRAAx] sndT (sndT x) ≐ originalData U V j p zero z := by
    ipra_pair_simp using [x, classData]
  have read : inst2 classBody a x = qmul (nativeTwist q' o' d' c' (succ a))
      (sum kernelBody (fstT x) (pairT (q'*d') (pairT a (sndT (sndT x))))) := by
    simp only [classBody, inst2, subst_nativeTwist, subst_qmul, subst_sum, subst_pairT, subst_fstT,
      subst_sndT, PTm.subst_mul, PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, q', o', d', c', b]
  change Γ ⊢[PRAAx] inst2 classBody a x ≐ _
  rw [read]
  apply qmul_congr
  · ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [hq, ho, hd, hc, .eqRefl _]
  · exact GaussianRationalFiniteSum.sum_index_congr kernelBody hK
      (congrPairT (congrMul hq hd) (congrPairT (.eqRefl a) clocks))

private theorem row_factor (q o d c s a b U V j p z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    let P := q*d
    let f := primeThetaBody (originalBody rawCharacterBody)
    let input := pairT d (originalData U V j p (characterData q o c s) z)
    Γ ⊢[PRAAx] inst3 (latticeBody f) b a (pairT P input) ≐
      qmul (nativeTwist q o d c (succ a)) (gaussianWeight ((P*b+succ a)*U) V j z p) := by
  intro P f input
  have next := (add_succ (Γ := Γ) (P*b) a).eqSymm
  have coef : Γ ⊢[PRAAx] nativeTwist q o d c (succ (P*b+a)) ≐ nativeTwist q o d c (P*b+succ a) := by
    ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, .eqRefl o, .eqRefl d, .eqRefl c, next]
  have weight : Γ ⊢[PRAAx] gaussianWeight (succ (P*b+a)*U) V j z p ≐ gaussianWeight ((P*b+succ a)*U) V j z p := by
    ipra_congr (gaussianWeight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [congrMul next (.eqRefl U), .eqRefl V, .eqRefl j, .eqRefl z, .eqRefl p]
  exact (lattice_at f P b a input).eqTrans ((native_theta_row q o d c s (P*b+a) U V j p z).eqTrans
    (qmul_congr (coef.eqTrans (native_twist_period q o d c b (succ a) hq hd)) weight))

private theorem column_factor (q o d c s K a U V j p z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    let P := q*d
    let f := primeThetaBody (originalBody rawCharacterBody)
    let input := pairT d (originalData U V j p (characterData q o c s) z)
    Γ ⊢[PRAAx] column (latticeBody f) a K (pairT P input) ≐
      qmul (nativeTwist q o d c (succ a)) (kernelSum P a K U V j p z) := by
  intro P f input
  let w := nativeTwist q o d c (succ a)
  let x := pairT P (pairT a (originalData U V j p zero z))
  refine Prf.eqTrans ?_ (sum_multiply kernelBody w K x)
  unfold column
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_block] with [hq, hd] using
    [x, w, P, input, subst_characterData, subst_originalData, subst_pairT, subst_nativeTwist]
  simp only [← GaussianRationalFubini.column_body_at]
  let sh (t : PTm n) := Syn.shift t
  let b : PTm (n+1) := var 0
  let P' := sh q*sh d
  let w' := nativeTwist (sh q) (sh o) (sh d) (sh c) (succ (sh a))
  let x' := pairT P' (pairT (sh a) (originalData (sh U) (sh V) (sh j) (sh p) zero (sh z)))
  let input' := pairT (sh d) (originalData (sh U) (sh V) (sh j) (sh p) (characterData (sh q) (sh o) (sh c) (sh s)) (sh z))
  have read := row_factor (sh q) (sh o) (sh d) (sh c) (sh s) (sh a) b (sh U) (sh V) (sh j) (sh p) (sh z) hq hd
  exact (column_entry (latticeBody f) b (sh a) (pairT P' input')).eqTrans
    (read.eqTrans ((multiply_body_at kernelBody w' b x').eqTrans
      (qmul_congr (.eqRefl _) (kernel_at P' (sh a) b (sh U) (sh V) (sh j) (sh p) (sh z)))).eqSymm)

/-- A complete aligned primitive prefix is exactly its sum over residue
classes, with the original sampled coefficient factored out of each
class and the original Gaussian clocks at every lattice point. -/
theorem native_theta_class_fold (q o d c s K U V j p z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] thetaSum rawCharacterBody (q*d*K) d U V j p (characterData q o c s) z ≐
      sum classBody (q*d) (classData q o d c K U V j p z) := by
  let P := q*d
  let f := primeThetaBody (originalBody rawCharacterBody)
  let input := pairT d (originalData U V j p (characterData q o c s) z)
  refine (finite_sum_by_class f P K input).eqTrans ?_
  unfold columnFirst
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_class] with [hq, hd] using
    [P, input, subst_characterData, subst_originalData, subst_pairT, subst_classData]
  simp only [← GaussianRationalFubini.column_sum_body_at]
  let sh (t : PTm n) := Syn.shift t
  let a : PTm (n+1) := var 0
  let P' := sh q*sh d
  let input' := pairT (sh d) (originalData (sh U) (sh V) (sh j) (sh p) (characterData (sh q) (sh o) (sh c) (sh s)) (sh z))
  exact (column_sum_at (latticeBody f) a (sh K) (pairT P' input')).eqTrans
    ((column_factor (sh q) (sh o) (sh d) (sh c) (sh s) (sh K) a (sh U) (sh V) (sh j) (sh p) (sh z) hq hd).eqTrans
      (class_at (sh q) (sh o) (sh d) (sh c) (sh K) a (sh U) (sh V) (sh j) (sh p) (sh z)).eqSymm)

/-- Specialize the class fold to the actual least primitive inducing
packet read by the theta detector. -/
theorem selected_native_theta_class_fold (Q o d c s K U V j p z : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    let q := conductor Q o
    let ord := primitiveOrdinal Q o
    Γ ⊢[PRAAx] thetaSum rawCharacterBody (q*d*K) d U V j p (nativeData Q o c s) z ≐
      sum classBody (q*d) (classData q ord d c K U V j p z) := by
  intro q ord
  have primitive := selected_induces Q o hQ ho
  unfold induces at primitive
  exact native_theta_class_fold q ord d c s K U V j p z (Common.pos_of_one_le primitive.andE₁) hd

/-- The residue represented by the last positive representative contributes zero. -/
theorem class_zero_residue (q o d c K U V j p z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] inst2 classBody (pred (q*d)) (classData q o d c K U V j p z) ≐ qzero := by
  have hd' := Common.pos_of_one_le (le_trans Common.one_le_two hd)
  have hP := Common.pos_of_one_le (Common.one_le_mul q d (Common.one_le_of_pos hq) (Common.one_le_of_pos hd'))
  have hterm : Γ ⊢[PRAAx] succ (pred (q*d)) ≐ q*d*one+zero :=
    hP.eqSymm.eqTrans (by ipra_ring)
  have hcoef : Γ ⊢[PRAAx] nativeTwist q o d c (succ (pred (q*d))) ≐ nativeTwist q o d c (q*d*one+zero) := by
    ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, .eqRefl o, .eqRefl d, .eqRefl c, hterm]
  have hzero := hcoef.eqTrans ((native_twist_period q o d c one zero hq hd').eqTrans (native_twist_zero q o d c hd))
  exact (class_at q o d c K (pred (q*d)) U V j p z).eqTrans
    ((qmul_congr hzero (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_left _))

/-- The aligned native fold uses exactly the positive nonzero residue representatives. -/
theorem native_theta_nonzero_class_fold (q o d c s K U V j p z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] thetaSum rawCharacterBody (q*d*K) d U V j p (characterData q o c s) z ≐
      sum classBody (pred (q*d)) (classData q o d c K U V j p z) := by
  have hd' := Common.pos_of_one_le (le_trans Common.one_le_two hd)
  have hP := Common.pos_of_one_le (Common.one_le_mul q d (Common.one_le_of_pos hq) (Common.one_le_of_pos hd'))
  let x := classData q o d c K U V j p z
  let R := pred (q*d)
  have last := class_zero_residue q o d c K U V j p z hq hd
  exact (native_theta_class_fold q o d c s K U V j p z hq hd').eqTrans
    ((GaussianRationalFiniteSum.sum_index_congr classBody hP (.eqRefl x)).eqTrans
      ((GaussianRationalFiniteSum.sum_succ classBody R x).eqTrans
        ((GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) last).eqTrans
          (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalFiniteSum.sum_canonical classBody R x)))))

#print axioms native_theta_nonzero_class_fold

#print axioms native_theta_class_fold
#print axioms selected_native_theta_class_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveClassFold
