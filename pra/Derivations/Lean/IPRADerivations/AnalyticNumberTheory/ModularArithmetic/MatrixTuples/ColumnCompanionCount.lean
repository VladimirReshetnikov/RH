import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTriangular
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularCount

/-! # The last companion lift counts all intertwiners

For a lower block with a coordinate system the weight profile may
be stated directly in terms of the cardinality of the full space
of intertwiners. No lift program appears in this profile. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid base pos)
open LeanProofs.IPRA.Algebra.FiniteFields
  (companionMatrix fieldData scalarMatrix subst_companionMatrix subst_fieldData)
open LeanProofs.IPRA.Combinatorics.FrameMoments
  (height alternatingProduct subst_height subst_alternatingProduct)
open PackedRectangle
  (homCount subst_homCount homCoordinates subst_homCoordinates lifts liftData subst_liftData
   upperLeft lowerMap upperRight splitMaps triangular_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p N d H r b T z K w y v A S B i X a : PTm n} {f : ZB} {U R E : PTm 2}

def homWeight (f : ZB) (p N d B z A : PTm n) :=
  Fm.all (pw (pw (Syn.shift p) (Syn.shift d)) (var 0) ≐
    homCount (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift A) (Syn.shift B) ⟶
    ZT.eq ((raw f).val (Syn.shift A) (rawData (Syn.shift p) (Syn.shift N) (Syn.shift z)))
      (alternatingProduct (pw (Syn.shift p) (Syn.shift d)) (pred (var 0))))

def blockHomWeights (f : ZB) (p N i S T d B z : PTm n) :=
  Fm.all (lt (var 0) (pw (pw (Syn.shift p) (Syn.shift i)) (monus (Syn.shift N) (Syn.shift i))) ⟶
    homWeight f (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift B) (Syn.shift z)
      (blockCode (Syn.shift p) (Syn.shift N) (Syn.shift i) (Syn.shift S) (Syn.shift T) (var 0)))

ipra_subst homWeight [Syn.shift_subst,Syn.subst_shift,subst_homCount,ZT.subst_eq,ZB.subst_val,
  subst_rawData,subst_alternatingProduct]
ipra_subst blockHomWeights [Syn.shift_subst,Syn.subst_shift,subst_homWeight,subst_blockCode]

theorem homWeight_at (h : Γ ⊢[PRAAx] homWeight f p N d B z A)
    (e : Γ ⊢[PRAAx] pw (pw p d) a ≐ homCount p N d A B) :
    Γ ⊢[PRAAx] ZT.eq ((raw f).val A (rawData p N z)) (alternatingProduct (pw p d) (pred a)) := by
  unfold homWeight at h
  ipra_elim h at a with [e] using [subst_homCount,ZT.subst_eq,ZB.subst_val,
    subst_rawData,subst_alternatingProduct]

theorem blockHomWeights_at (h : Γ ⊢[PRAAx] blockHomWeights f p N i S T d B z)
    (hx : Γ ⊢[PRAAx] lt X (pw (pw p i) (monus N i))) :
    Γ ⊢[PRAAx] homWeight f p N d B z (blockCode p N i S T X) := by
  unfold blockHomWeights at h
  ipra_elim h at X with [hx] using [subst_homWeight,subst_blockCode]

def companionCoordinates (U E : PTm 2) (p d H r b T K w v : PTm n) :=
  homCoordinates U scalarMatrix E p d (monus (d*r) (d*b)) K T (companionMatrix p d H)
    w (fieldData p d H) v

ipra_subst companionCoordinates [subst_homCoordinates,subst_companionMatrix,subst_fieldData]

theorem companion_count (X : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hb : Γ ⊢[PRAAx] le b r)
    (e : Γ ⊢[PRAAx] companionCoordinates U E p d H r b T K w v) :
    Γ ⊢[PRAAx] height (lifts upperLeft (lowerMap U scalarMatrix) upperRight) K
      (liftData p (d*b) d (monus (d*r) (d*b)) (pw p d) (companionData p d H r b w)) X ≐
      homCount p (d*r) d (blockCode p (d*r) (d*b) (standard p d H r) T X) (companionMatrix p d H) := by
  unfold standard
  ipra_rw [blockCode_copies _ T X (base h) h.andE₂.andE₁ hb] using [subst_homCount]
  exact triangular_count _ _ (pos h) (eq_add_of_le (mul_le_mul_left d hb)) e

theorem companionLast_of_coordinates (h : Γ ⊢[PRAAx] valid p d H) (hb : Γ ⊢[PRAAx] le b r)
    (e : Γ ⊢[PRAAx] companionCoordinates U E p d H r b T K w v)
    (hw : Γ ⊢[PRAAx] blockHomWeights f p (d*r) (d*b) (standard p d H r) T d (companionMatrix p d H) z) :
    Γ ⊢[PRAAx] companionLast f U p d H r b T z K w := by
  unfold companionLast lastProfile lastRow lastWeight
  ipra_enter [hx,ha] with [h,hb,e,hw] using [subst_valid,subst_companionCoordinates,
    subst_blockHomWeights,subst_standard,subst_companionMatrix,subst_companionData,
    subst_height,subst_liftData,ZT.subst_eq,ZB.subst_val,subst_blockCode,subst_rawData,subst_alternatingProduct]
  exact homWeight_at (blockHomWeights_at hw hx) (ha.eqTrans (companion_count _ h hb e))

theorem companionCase_of_coordinates (h : Γ ⊢[PRAAx] valid p d H) (hb : Γ ⊢[PRAAx] le b r)
    (hk : Γ ⊢[PRAAx] le one K)
    (hs : Γ ⊢[PRAAx] splitMaps U R p d (monus (d*r) (d*b)) K w y)
    (e : Γ ⊢[PRAAx] companionCoordinates U E p d H r b T K w v)
    (hw : Γ ⊢[PRAAx] blockHomWeights f p (d*r) (d*b) (standard p d H r) T d (companionMatrix p d H) z) :
    Γ ⊢[PRAAx] companionCase f U R p d H r b T z :=
  companionCase_of_split hk hs (companionLast_of_coordinates h hb e hw)

#print axioms companion_count
#print axioms companionCase_of_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
