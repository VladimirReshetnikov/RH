import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeriodComparison

/-! # A common rotation count for all columns

Each significant column uses an input selected from the column
number. The rotation precision depends on this input. The sample
count only depends on the common degree bound, so it works for
the whole matrix in the rank test. -/

set_option autoImplicit false
set_option maxHeartbeats 4180000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianBalancedRadiusSyntax (unit subst_unit)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq squaredTolerance
  subst_bounded subst_distanceBounded subst_qnormSq subst_squaredTolerance)
open GaussianRationalOrbitMoments (profiles sharedPrecision subst_profiles subst_sharedPrecision)
open GaussianRationalReciprocal (qone subst_qone)
open GaussianRationalRelativeNormAlgebra (centralTerms fixedKernel subst_centralTerms subst_fixedKernel)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open RationalArgmin (rationalLE subst_rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {P U W C g t I V a f b r F R u : PTm 2}
  {J p k M x L S Y m B T d A Q D E H : PTm n}

def profileAt (P U W C g t I V a f b r F R : PTm 2)
    (J p k M x L S Y m j B T d A Q D E H : PTm n) :=
  let h := binaryLength d
  let N := unit (succ h)
  let z := pairT N x
  let l := sharedPrecision F M z d h Q
  let i := pairedPeak Y m j
  let y := pairedValue Y i j
  lt i m ⟶ rationalLE (squaredTolerance B T) (qnormSq y) ⟶
    coveredSums P U W C g t I V N M x L S Y m j B T ⋏
    fixedKernel U a t N M x ⋏
    profiles P t a f r F M x d h l A Q D ⋏
    le (ap2 (sumF r) M z * (num 3*A) * (L*T)) ((two*S*B)*(D*Q)) ⋏
    centralTerms f b M z y ⋏ bounded y H one ⋏
    distanceBounded qone (sum (qmul b a) M z) E (L*T) ⋏
    le (H*E) (two*S*B) ⋏ periodErrors P W t R J p k j N M x (two*(two*S)*B) (L*T)

ipra_subst profileAt [subst_pairedPeak,subst_pairedValue,subst_unit,PTm.subst_succ,
  subst_binaryLength,subst_pairT,subst_sharedPrecision,subst_rationalLE,subst_squaredTolerance,
  subst_qnormSq,subst_coveredSums,subst_fixedKernel,subst_profiles,subst_le,subst_ap2,
  PTm.subst_mul,PTm.subst_num,InductTactics.subst_two,subst_centralTerms,subst_bounded,
  subst_distanceBounded,subst_qone,subst_sum,subst_periodErrors]

def profileChecks (P U W C g t I V a f b r F R u : PTm 2)
    (J p k M x L S Y m B T d A Q D E H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ profileAt P U W C g t I V a f b r F R
    (Syn.shift J) (Syn.shift p) (Syn.shift k) (Syn.shift M) (inst2 u (var 0) (Syn.shift x))
    (Syn.shift L) (Syn.shift S) (Syn.shift Y) (Syn.shift m) (var 0) (Syn.shift B) (Syn.shift T)
    (Syn.shift d) (Syn.shift A) (Syn.shift Q) (Syn.shift D) (Syn.shift E) (Syn.shift H))

ipra_subst profileChecks [Syn.shift_subst,Syn.subst_shift,subst_profileAt,subst_inst2]

theorem kernel_checks_of_profiles
    (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] le one Q) (ha : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] profileChecks P U W C g t I V a f b r F R u J p k M x L S Y m B T d A Q D E H) :
    Γ ⊢[PRAAx] kernelChecks P U W C g t u (unit (succ (binaryLength d))) M x L S Y Y m k B T := by
  unfold kernelChecks
  ipra_enter [hj] with [ht,hl,hd,hq,ha] using [subst_kernelAt,subst_unit,PTm.subst_succ,
    subst_binaryLength]
  have row := h.allOpen.wk.impE hj
  unfold kernelAt
  ipra_enter [hp,hy] with [ht,hl,hd,hq,ha,hj,row]
  ipra_rcases (row.impE hp).impE hy as ⟨cover,fixed,rows,fit,center,cap,scalar,room,periods⟩
  exact kernel_test_of_profiles ht hl hd hq hj ha hy cover fixed rows fit center cap scalar room periods

#print axioms kernel_checks_of_profiles

end LeanProofs.IPRA.Analysis.RationalColumnPeak
