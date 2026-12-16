import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameThirdAnchor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameAnchorAlignment


/-! # Reduce frame separation to three lattice comparisons on retained terms -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalCosetCode (Family)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open FrameColors (args subst_args)
open RationalSplitColumn (Motion)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open FrameWords (index subst_index)

namespace FrameLattices

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i k x y z G b n j f : PTm q}

def comparisons (C : FrameLattices) (K : PTm 2) (N x b n j f i : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.separated (Syn.shift i) (var 0) (Syn.shift x)
      (C.words.anchor K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
        (Syn.shift j) (Syn.shift f) (Syn.shift i))
      (C.words.secondAnchor K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
        (Syn.shift j) (Syn.shift f) (Syn.shift i)) (Syn.shift n))

def coordinatesAt (C : FrameLattices) (K : PTm 2) (N x b n j f i : PTm q) :=
  let z := pairT i x
  let a := pairT (C.words.anchor K N x b n j f i) x
  C.aligned z a ⋏
    C.extended i x n (C.words.anchor K N x b n j f i) (C.words.secondAnchor K N x b n j f i) ⋏
    C.upper i x n f (C.words.thirdAnchor K N x b n j f i) ⋏
    C.motion.read C.lift C.complement (inst1 C.coordinates z) n z a ⋏
    C.padding.short C.motion C.lift C.complement (inst1 C.coordinates z) n z z a

def checks (C : FrameLattices) (K : PTm 2) (N x b n j f : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.ready (pairT (var 0) (Syn.shift x)) (Syn.shift b) (Syn.shift n) (Syn.shift j) (Syn.shift f) ⋏
    C.coordinatesAt K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f) (var 0) ⋏
    C.comparisons K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f) (var 0))

def tests (C : FrameLattices) (K : PTm 2) (N x G b n j f : PTm q) :=
  C.words.ranks K N x n ⋏ C.words.bounded K N x G b n f ⋏ C.checks K N x b n j f

ipra_subst comparisons [Syn.shift_subst,Syn.subst_shift,subst_separated,FrameWords.subst_anchor,
  FrameWords.subst_secondAnchor]
ipra_subst coordinatesAt [subst_aligned,subst_extended,FrameWords.subst_secondAnchor,subst_upper,
  FrameWords.subst_thirdAnchor,Motion.subst_read,RationalSplitColumn.Padding.subst_short,subst_inst1,FrameWords.subst_anchor]
ipra_subst checks [Syn.shift_subst,Syn.subst_shift,subst_ready,subst_coordinatesAt,subst_comparisons]
ipra_subst tests [FrameWords.subst_ranks,FrameWords.subst_bounded,subst_checks]

theorem at_row (h : Γ ⊢[PRAAx] C.tests K N x G b n j f)
    (hi : Γ ⊢[PRAAx] lt i N) (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] C.ready (pairT i x) b n j f ⋏ C.coordinatesAt K N x b n j f i ⋏
      C.comparisons K N x b n j f i := by
  have c := h.andE₂.andE₂
  ipra_elim c at i with [hi,on] using [checks,subst_ready,subst_coordinatesAt,subst_comparisons]

theorem compare (h : Γ ⊢[PRAAx] C.comparisons K N x b n j f i)
    (hk : Γ ⊢[PRAAx] lt k N) (yes : Γ ⊢[PRAAx] neg (inst2 K k x ≐ zero)) :
    Γ ⊢[PRAAx] C.separated i k x (C.words.anchor K N x b n j f i) (C.words.secondAnchor K N x b n j f i) n := by
  ipra_elim h at k with [hk,yes] using [comparisons,subst_separated,FrameWords.subst_anchor,
    FrameWords.subst_secondAnchor]

theorem common_coordinates
    (l : Γ ⊢[PRAAx] C.coordinatesAt K N x b n j f i)
    (r : Γ ⊢[PRAAx] C.coordinatesAt K N x b n j f k)
    (eq : Γ ⊢[PRAAx] C.words.anchor K N x b n j f i ≐ C.words.anchor K N x b n j f k) :
    Γ ⊢[PRAAx] C.aligned (pairT i x) (pairT k x) := by
  refine aligned_via l.andE₁ ?_
  ipra_rw [eq] using [subst_aligned]
  exact r.andE₁

theorem move_to_anchor (sg : Γ ⊢[PRAAx] symmetric G (two*f))
    (pg : Γ ⊢[PRAAx] positivePivots G (two*f)) (ig : Γ ⊢[PRAAx] integerMatrix G (two*f))
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n)
    (h : Γ ⊢[PRAAx] C.tests K N x G b n j f)
    (hi : Γ ⊢[PRAAx] lt i N) (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    let a := C.words.anchor K N x b n j f i
    Γ ⊢[PRAAx] C.recorded (pairT i x) (pairT a x) n := by
  have r := FrameWords.representative (j := j) sg pg ig hb hf hn h.andE₂.andE₁ hi on
  have l := at_row h hi on
  have a := at_row h r.andE₁ r.andE₂.andE₁
  have row := l.andE₂.andE₁
  have other := a.andE₂.andE₁
  unfold coordinatesAt at row other
  ipra_rcases row as ⟨align,_,_,read,short⟩
  ipra_rcases other as ⟨_,_,_,target,_⟩
  exact .andI (move l.andE₁ a.andE₁ read target align r.andE₂.andE₂) (.andI read short)

theorem move_to_second (sg : Γ ⊢[PRAAx] symmetric G (two*f))
    (pg : Γ ⊢[PRAAx] positivePivots G (two*f)) (ig : Γ ⊢[PRAAx] integerMatrix G (two*f))
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n)
    (h : Γ ⊢[PRAAx] C.tests K N x G b n j f)
    (hi : Γ ⊢[PRAAx] lt i N) (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    let a := C.words.anchor K N x b n j f i
    let c := C.words.secondAnchor K N x b n j f i
    Γ ⊢[PRAAx] C.settled (pairT i x) (pairT a x) (pairT c x) n := by
  have r := FrameWords.second_representative (j := j) sg pg ig hb hf hn h.andE₂.andE₁ hi on
  have l := at_row h hi on
  have c := at_row h r.andE₁ r.andE₂.andE₁
  have tail := r.andE₂.andE₂
  have align := common_coordinates l.andE₂.andE₁ c.andE₂.andE₁ tail.andE₁
  refine settle l.andE₁ c.andE₁.andE₁ align
    (move_to_anchor sg pg ig hb hf hn h hi on) ?_ tail.andE₂.andE₂
  ipra_rw [tail.andE₁] using [subst_recorded]
  exact move_to_anchor sg pg ig hb hf hn h r.andE₁ r.andE₂.andE₁

theorem at_pair (sg : Γ ⊢[PRAAx] symmetric G (two*f))
    (pg : Γ ⊢[PRAAx] positivePivots G (two*f)) (ig : Γ ⊢[PRAAx] integerMatrix G (two*f))
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n)
    (h : Γ ⊢[PRAAx] C.tests K N x G b n j f)
    (hi : Γ ⊢[PRAAx] lt i N) (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (hk : Γ ⊢[PRAAx] lt k N) (yes : Γ ⊢[PRAAx] neg (inst2 K k x ≐ zero))
    (colors : Γ ⊢[PRAAx] C.words.colors.same i k (args x b n j f))
    (eq : Γ ⊢[PRAAx] C.words.matchesFrame i k x b n j f) : Γ ⊢[PRAAx] i ≐ k := by
  have l := at_row h hi on
  have r := at_row h hk yes
  have first := FrameWords.same_anchor N on yes colors
  have second := FrameWords.second_anchor_same N on yes colors
  have align := common_coordinates l.andE₂.andE₁ r.andE₂.andE₁ first
  have li := l.andE₂.andE₁.andE₂
  have rk := r.andE₂.andE₁.andE₂
  refine unique l.andE₁ r.andE₁ align (compare l.andE₂.andE₂ hk yes)
    (move_to_second sg pg ig hb hf hn h hi on) ?_ li.andE₁ ?_ li.andE₂.andE₁ ?_ eq
  · ipra_rw [first,second] using [subst_settled]
    exact move_to_second sg pg ig hb hf hn h hk yes
  · ipra_rw [first,second] using [subst_extended]
    exact rk.andE₁
  ipra_rw [FrameWords.third_anchor_same N on yes colors] using [subst_upper]
  exact rk.andE₂.andE₁

theorem separate (sg : Γ ⊢[PRAAx] symmetric G (two*f))
    (pg : Γ ⊢[PRAAx] positivePivots G (two*f)) (ig : Γ ⊢[PRAAx] integerMatrix G (two*f))
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n)
    (h : Γ ⊢[PRAAx] C.tests K N x G b n j f) :
    Γ ⊢[PRAAx] C.words.separates K N x b n j f := by
  unfold FrameWords.separates
  ipra_enter [hi,on] with [sg,pg,ig,hb,hf,hn,h] using [FrameWords.subst_isolated,subst_tests,
    subst_symmetric,subst_positivePivots,subst_integerMatrix]
  unfold FrameWords.isolated
  ipra_enter [hk,yes,colors,e] with [hi,on,sg,pg,ig,hb,hf,hn,h] using [FrameWords.subst_matchesFrame,
    FrameColors.subst_same,subst_args,subst_tests,subst_symmetric,subst_positivePivots,subst_integerMatrix]
  exact at_pair sg pg ig hb hf hn h hi on hk yes colors e

theorem realize (sg : Γ ⊢[PRAAx] symmetric G (two*f))
    (pg : Γ ⊢[PRAAx] positivePivots G (two*f)) (ig : Γ ⊢[PRAAx] integerMatrix G (two*f))
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n)
    (h : Γ ⊢[PRAAx] C.tests K N x G b n j f) :
    Γ ⊢[PRAAx] C.words.realized K N x G b n j f :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ (separate sg pg ig hb hf hn h))

#print axioms common_coordinates
#print axioms move_to_anchor
#print axioms move_to_second
#print axioms separate
#print axioms realize

end FrameLattices
end LeanProofs.IPRA.Analysis.RationalLatticeBox
