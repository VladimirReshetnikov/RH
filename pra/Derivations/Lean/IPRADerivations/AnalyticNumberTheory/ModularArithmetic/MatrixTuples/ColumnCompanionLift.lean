import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCopies
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCosetCertificate
import IPRADerivations.Algebra.FiniteFields.Words.CompanionBlocks

/-! # Primary block cancellation with the companion scalar system

The upper block is a direct sum of copies of the companion. At each
fixed lower-right block, a nonempty split list of lower generators
and the final weight identification suffice to cancel the sum over
the free upper-right block. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid base)
open LeanProofs.IPRA.Algebra.FiniteFields
  (companionMatrix companionBlocks fieldData scalarMatrix companion_lift_steps
   subst_companionMatrix subst_companionBlocks subst_fieldData)
open PackedRectangle (lowerMap upperLeft upperRight splitMaps subst_splitMaps mapData subst_mapData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H r b T z K w y : PTm n} {f : ZB} {U R : PTm 2}

def standard (p d H r : PTm n) := copiesMatrix p d r (companionMatrix p d H)

def companionData (p d H r b w : PTm n) :=
  mapData p (d*b) d (monus (d*r) (d*b)) (companionBlocks p d H b)
    (companionMatrix p d H) w (fieldData p d H)

def companionLast (f : ZB) (U : PTm 2) (p d H r b T z K w : PTm n) :=
  lastProfile f upperLeft (lowerMap U scalarMatrix) upperRight p (d*r) (d*b)
    (standard p d H r) T d K z (companionData p d H r b w)

def companionCertificate (f : ZB) (U R : PTm 2) (p d H r b T z a : PTm n) :=
  let K := fstT a
  let w := fstT (sndT a)
  let y := sndT (sndT a)
  le one K ⋏ splitMaps U R p d (monus (d*r) (d*b)) K w y ⋏ companionLast f U p d H r b T z K w

def companionCase (f : ZB) (U R : PTm 2) (p d H r b T z : PTm n) :=
  blockVoid f p (d*r) (d*b) (standard p d H r) T z ⋎
    Fm.ex (companionCertificate f U R (Syn.shift p) (Syn.shift d) (Syn.shift H)
      (Syn.shift r) (Syn.shift b) (Syn.shift T) (Syn.shift z) (var 0))

ipra_subst standard [subst_copiesMatrix,subst_companionMatrix]
ipra_subst companionData [subst_mapData,subst_companionBlocks,subst_companionMatrix,subst_fieldData]
ipra_subst companionLast [subst_lastProfile,subst_standard,subst_companionData]
ipra_subst companionCertificate [subst_splitMaps,subst_companionLast]
ipra_subst companionCase [Syn.shift_subst,Syn.subst_shift,subst_blockVoid,subst_standard,subst_companionCertificate]

theorem companionCase_of_split (hk : Γ ⊢[PRAAx] le one K)
    (hs : Γ ⊢[PRAAx] splitMaps U R p d (monus (d*r) (d*b)) K w y)
    (e : Γ ⊢[PRAAx] companionLast f U p d H r b T z K w) :
    Γ ⊢[PRAAx] companionCase f U R p d H r b T z := by
  refine .orI₂ (.exI (pairT K (pairT w y)) ?_)
  simp only [subst_companionCertificate,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  simp only [companionCertificate]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_splitMaps,subst_companionLast]
  exact .andI hk (.andI hs e)

theorem companion_sum (h : Γ ⊢[PRAAx] valid p d H) (hb : Γ ⊢[PRAAx] le one b)
    (a : Γ ⊢[PRAAx] companionCase f U R p d H r b T z) :
    Γ ⊢[PRAAx] ZT.eq (blockSum f p (d*r) (d*b) (standard p d H r) T z) (ZT.ofNat zero) := by
  unfold companionCase at a
  ipra_cases a as [off,on] with [h,hb]
  · exact block_zero_of_void off
  ipra_rcases on as ⟨e⟩ with [h,hb] using
    [subst_valid,subst_blockSum,subst_standard,ZT.subst_eq,ZT.subst_ofNat]
  exact blockCase_zero (base h) h.andE₂.andE₁
    (blockCase_of_cosets (base h) hb e.andE₁ (companion_lift_steps _ h e.andE₂.andE₁) e.andE₂.andE₂)

#print axioms companionCase_of_split
#print axioms companion_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
