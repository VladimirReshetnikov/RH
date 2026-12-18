import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFixedSum

/-! # The norm reduction with the concrete intertwiner test

The two counting hypotheses use a single standard coordinate system.
The frame hypothesis counts independent intertwining prefixes. The
cancellation hypothesis sums over matrices with a prescribed proper
prefix. All basis completions and changes of coordinates are internal. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular hiding initial subst_initial
open LeanProofs.IPRA.Combinatorics.FrameMoments
  (profile alternatingProduct subst_alternatingProduct columnWeights)
open LeanProofs.IPRA.Foundations.SignedGram (square)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d r S y j : PTm n} {f : ZB} {t : PTm 2}

def countTest (f : ZB) (t : PTm 2) (p d r S y j : PTm n) :=
  let x := inputs p (d*r) d S y
  prefixCounts f t test p (d*r) (d*j) (pw p d) j (survivors p (d*r) one) x (pairT j x)

def frameCounts (f : ZB) (t : PTm 2) (p d r S y : PTm n) :=
  Fm.all (le one (var 0) ⟶ le (var 0) (Syn.shift r) ⟶
    countTest f t (Syn.shift p) (Syn.shift d) (Syn.shift r) (Syn.shift S) (Syn.shift y) (var 0))

def cancelTest (f : ZB) (p d r S y j : PTm n) :=
  stable p (d*r) S (d*j) ⋏
    ZT.eq (fixedSum f p (d*r) (d*j) S (inputs p (d*r) d S y)) (ZT.ofNat zero)

def properCancellation (f : ZB) (p d r S y : PTm n) :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift r) ⟶
    cancelTest f (Syn.shift p) (Syn.shift d) (Syn.shift r) (Syn.shift S) (Syn.shift y) (var 0))

ipra_subst countTest [subst_prefixCounts,subst_survivors,subst_inputs]
ipra_subst frameCounts [Syn.shift_subst,Syn.subst_shift,subst_countTest]
ipra_subst cancelTest [subst_stable,ZT.subst_eq,ZT.subst_ofNat,subst_fixedSum,subst_inputs]
ipra_subst properCancellation [Syn.shift_subst,Syn.subst_shift,subst_cancelTest]

theorem frameCounts_at (h : Γ ⊢[PRAAx] frameCounts f t p d r S y)
    (hj1 : Γ ⊢[PRAAx] le one j) (hj : Γ ⊢[PRAAx] le j r) :
    Γ ⊢[PRAAx] countTest f t p d r S y j := by
  unfold frameCounts at h
  ipra_elim h at j with [hj1,hj] using [subst_countTest]

theorem cancellation_at (h : Γ ⊢[PRAAx] properCancellation f p d r S y)
    (hj1 : Γ ⊢[PRAAx] le one j) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cancelTest f p d r S y j := by
  unfold properCancellation at h
  ipra_elim h at j with [hj1,hj] using [subst_cancelTest]

theorem proper_tests (hf : Γ ⊢[PRAAx] field p (d*r))
    (hc : Γ ⊢[PRAAx] classWeight f p (d*r) (inputs p (d*r) d S y))
    (hr : Γ ⊢[PRAAx] frameCounts f t p d r S y)
    (hz : Γ ⊢[PRAAx] properCancellation f p d r S y) :
    Γ ⊢[PRAAx] belowTests f t test p d r (survivors p (d*r) one) (inputs p (d*r) d S y) := by
  unfold belowTests
  ipra_enter [hj,hj1] with [hf,hc,hr,hz] using [subst_field,subst_classWeight,subst_inputs,subst_frameCounts,
    subst_properCancellation,subst_frameTests,subst_survivors]
  refine .andI (frameCounts_at hr hj1 (le_of_lt hj)) ?_
  have z := cancellation_at hz hj1 hj
  have hi := mul_le_mul_left (Syn.shift d) (le_of_lt hj)
  unfold columnWeights
  ipra_enter [hb] with [hf,hc,z,hi] using [subst_field,subst_classWeight,subst_cancelTest,
    subst_inputs,subst_survivors,subst_testData,Foundations.SignedIncidence.subst_column,
    InductTactics.ztShift]
  apply ZT.derive
  exact (ZT.toZ_eq (fixed_column (Syn.shift (Syn.shift y)) hf hi hb z.andE₁ hc)).trans
    (ZT.toZ_eq z.andE₂)

theorem top_tests (hf : Γ ⊢[PRAAx] field p (d*r)) (hr : Γ ⊢[PRAAx] le one r)
    (hs : Γ ⊢[PRAAx] belongs p (d*r) one S)
    (hc : Γ ⊢[PRAAx] classWeight f p (d*r) (inputs p (d*r) d S y))
    (h : Γ ⊢[PRAAx] frameCounts f t p d r S y)
    (ht : Γ ⊢[PRAAx] ZT.eq (f.val (groupRank p (d*r) one S) (inputs p (d*r) d S y))
      (alternatingProduct (pw p d) (pred r))) :
    Γ ⊢[PRAAx] frameTests f t test p d r r (survivors p (d*r) one) (inputs p (d*r) d S y)
      (alternatingProduct (pw p d) (pred r)) := by
  refine .andI (frameCounts_at h hr (le_refl _)) ?_
  unfold columnWeights
  ipra_enter [hb] with [hf,hs,hc,ht] using [subst_field,subst_belongs,subst_classWeight,subst_inputs,
    subst_groupRank,subst_survivors,subst_testData,subst_alternatingProduct,ZB.subst_val,
    Foundations.SignedIncidence.subst_column,InductTactics.ztShift]
  apply ZT.derive
  refine (ZT.toZ_eq (full_column _ _ (Syn.shift y) hf hb hs)).trans ?_
  exact (ZT.toZ_eq (class_conjugate hf (basis_belongs hf hb) hs hc)).trans (ZT.toZ_eq ht)

/-- The square norm follows from the frame counts, the proper-prefix
cancellation, and the single value of the class weight at the source. -/
theorem norm_of_intertwiners (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le one r) (hs : Γ ⊢[PRAAx] belongs p (d*r) one S)
    (hc : Γ ⊢[PRAAx] classWeight f p (d*r) (inputs p (d*r) d S y))
    (hw : Γ ⊢[PRAAx] profile f t (pw p d) r (survivors p (d*r) one) (inputs p (d*r) d S y))
    (h : Γ ⊢[PRAAx] frameCounts f t p d r S y)
    (hz : Γ ⊢[PRAAx] properCancellation f p d r S y)
    (ht : Γ ⊢[PRAAx] ZT.eq (f.val (groupRank p (d*r) one S) (inputs p (d*r) d S y))
      (alternatingProduct (pw p d) (pred r))) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (monus (pw p (d*r)) one) *
      (square f).sum (survivors p (d*r) one) (inputs p (d*r) d S y))
      (ZT.ofNat (r * survivors p (d*r) one)) := by
  have hf : Γ ⊢[PRAAx] field p (d*r) := .andI hp.andE₁ (.andI (Common.one_le_mul _ _ hd hr) hp)
  exact norm_of_bases hp hd hr hw (proper_tests hf hc h hz) (top_tests hf hr hs hc h ht)

#print axioms norm_of_intertwiners

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
