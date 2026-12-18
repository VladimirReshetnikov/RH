import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRealRotationBounds

/-! # Sampled rotations from pairs of real and imaginary rows

Supply the real and imaginary parts for the comparison matrices
and the sampled output. The same paired estimates work for the
identity and for a central projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalRealification

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalMatrixAlgebra
open RationalMatrixFamilies (isometryDefect subst_isometryDefect uniformDefects rowDiscrepancies
  output output_at parameters subst_parameters subst_mix)
open RationalMatrixTraceAndProjectors (subst_matSub)
open RationalMetricTraceInequalities (subst_hsNormSq)
open RationalSignedPairing (moved moved_at)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y V P Q R F : PTm 2}
  {H M W A B s J N x y v p q r α D c i : PTm n}

def pairedRows (V X Y : PTm 2) (s J v x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let t := Syn.shift s
    matEq (inst2 V (var 0) (Syn.shift v))
      (realify (inst2 X (var 0) (Syn.shift x)) (inst2 Y (var 0) (Syn.shift y)) t t) (t*two) (t*two))

def pairedIsometries (X Y : PTm 2) (H c s J x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    rationalLE (multiply (natCode (two*(Syn.shift c*Syn.shift c)))
      (isometryEnergy (Syn.shift H) (inst2 X (var 0) (Syn.shift x))
        (inst2 Y (var 0) (Syn.shift y)) (Syn.shift s))) scalarOne)

def pairedDiscrepancies (X Y P Q : PTm 2) (H A B s J x y p q D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    rationalLE (multiply (natCode (Syn.shift D))
      (discrepancyEnergy (Syn.shift H) (inst2 X (var 0) (Syn.shift x)) (inst2 Y (var 0) (Syn.shift y))
        (Syn.shift A) (Syn.shift B) (inst2 P (var 0) (Syn.shift p)) (inst2 Q (var 0) (Syn.shift q))
        (Syn.shift s))) (natCode (Syn.shift s)))

ipra_subst pairedRows [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_realify,subst_inst2]
ipra_subst pairedIsometries [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_multiply,
  subst_natCode,subst_isometryEnergy,subst_inst2,subst_scalarOne]
ipra_subst pairedDiscrepancies [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_multiply,
  subst_natCode,subst_discrepancyEnergy,subst_inst2]

theorem pairedRows_at (h : Γ ⊢[PRAAx] pairedRows V X Y s J v x y) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] matEq (inst2 V i v) (realify (inst2 X i x) (inst2 Y i y) s s) (s*two) (s*two) := by
  ipra_elim h at i with [hi] using [pairedRows,subst_matEq,subst_realify,subst_inst2]

theorem uniformDefects_of_pairs (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (vr : Γ ⊢[PRAAx] pairedRows V X Y s J v x y)
    (bounds : Γ ⊢[PRAAx] pairedIsometries X Y H c s J x y) :
    Γ ⊢[PRAAx] uniformDefects V (doubleMetric H s) c (s*two) J v := by
  unfold uniformDefects
  ipra_enter [hi] with [hs,hp,vr] using [subst_symmetric,subst_positivePivots,subst_pairedRows,
    subst_doubleMetric,subst_rationalLE,subst_hsNormSq,subst_isometryDefect,subst_inst2,
    subst_multiply,subst_natCode,subst_scalarOne]
  exact isometry_bound hs hp (pairedRows_at vr hi) (bounds.allOpen.wk.impE hi)

theorem rowDiscrepancies_of_pairs (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (rot : Γ ⊢[PRAAx] pairedRows V X Y s J v x y)
    (w : Γ ⊢[PRAAx] matEq W (realify A B s s) (s*two) (s*two))
    (out : Γ ⊢[PRAAx] pairedRows (moved F (output R)) P Q s J
      (pairT α (parameters M N (s*two) r)) p q)
    (bounds : Γ ⊢[PRAAx] pairedDiscrepancies X Y P Q H A B s J x y p q D) :
    let K := doubleMetric H s
    Γ ⊢[PRAAx] rowDiscrepancies R F V K K M W (s*two) N J r α v D (s*two) := by
  intro K
  unfold rowDiscrepancies K
  ipra_enter [hi] with [hs,hp,rot,w,out] using [subst_symmetric,subst_positivePivots,subst_pairedRows,
    subst_matEq,subst_realify,subst_doubleMetric,subst_rationalLE,subst_hsNormSq,subst_matSub,
    subst_matMul,subst_inst2,subst_multiply,subst_natCode,subst_parameters,subst_mix]
  refine discrepancy_bound hs hp (pairedRows_at rot hi) w ?_ (bounds.allOpen.wk.impE hi)
  exact matEq_trans (matEq_of_eq ((moved_at _ _ _ _ _).eqTrans (output_at _ _ _ _ _ _)).eqSymm)
    (pairedRows_at out hi)

#print axioms uniformDefects_of_pairs
#print axioms rowDiscrepancies_of_pairs

end LeanProofs.IPRA.Analysis.RationalRealification
