import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTorusOffDiagonal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-! Finite Fourier averaging in the order used after commuting the
translations of the normalized theta test vector. The zero translation
survives with multiplicity equal to the torsion quotient's cardinal. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusAverage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalReciprocal (qone)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open TerminalVacuumTorusCycles (cycle trivialFrequencies)
open TerminalVacuumTorusOffDiagonal (paid precision)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p P D x : PTm n) := pairT (pairT p P) (pairT D x)

def inner (f : PTm 2) (p P D j x : PTm n) := cycle p P D (inst2 f j x)
def term (f u : PTm 2) (p P D j x : PTm n) := qmul (inner f p P D j x) (inst2 u j x)

def body (f u : PTm 2) : PTm 2 :=
  term f u (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (var 0)
    (sndT (sndT (var 1)))

def observation (f u : PTm 2) (p P D N x : PTm n) := sum (body f u) (succ N) (data p P D x)

ipra_subst data
ipra_subst cycle [GaussianRationalTupleExpansion.subst_tupleSum,TerminalVacuumTorusCycles.subst_data]
ipra_subst inner [subst_cycle,subst_inst2]
ipra_subst term [subst_inner,subst_inst2]
ipra_subst TerminalVacuumTorusOffDiagonal.precision [TerminalVacuumTorusOffDiagonal.charge,
  TerminalVacuumTorusOffDiagonal.axisCap,CharacterRootSeparation.separationPrecision,
  CharacterRootSeparation.separationDenominator,CharacterCyclicRootMultiplication.cyclicProductBudget,
  CharacterRootWrappedProduct.wrapBudget,CharacterRootPhaseCutoffs.productBudget,
  CharacterRootQuarterProduct.fourthPowerBudget,CharacterRootComplement.complementProductBudget,
  CharacterRootQuarterSeparation.halfTurnDenominator,CharacterRootQuarterFactors.separationFactor,
  GaussianRootSchedule.subst_binaryLength,pw,one,two,subst_ap2,PTm.subst_num]

theorem term_at (f u : PTm 2) (p P D j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f u) j (data p P D x) ≐ term f u p P D j x := by
  simp only [body,inst2,subst_term,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have a := fst_pair (Γ := Γ) (pairT p P) (pairT D x)
  have b := snd_pair (Γ := Γ) (pairT p P) (pairT D x)
  ipra_congr (term f u (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst a).eqTrans (fst_pair _ _),(congrSnd a).eqTrans (snd_pair _ _),
      (congrFst b).eqTrans (fst_pair _ _),.eqRefl j,(congrSnd b).eqTrans (snd_pair _ _)] using [subst_term]

def live (f i : PTm 2) (P D N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    let j := succ (var 0)
    let k := inst2 i j (Syn.shift x)
    lt k (Syn.shift D) ⋏ le one (rem (entry (inst2 f j (Syn.shift x)) k) (Syn.shift P)))

/-- The surviving row is the unshifted theta sample at zero. Every
other row has its own nonzero coordinate witness, and the same
native phase precision is used across the entire quotient. -/
theorem normalization (f u i : PTm 2) (P D N x A t p : PTm n)
    (hP : Γ ⊢[PRAAx] le one P)
    (hz : Γ ⊢[PRAAx] trivialFrequencies P D (inst2 f zero x))
    (hzero : Γ ⊢[PRAAx] inst2 u zero x ≐ qone)
    (valid : Γ ⊢[PRAAx] live f i P D N x)
    (units : Γ ⊢[PRAAx] summandsBounded (shiftBody u) N x A one)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (precision P D t)) p) :
    Γ ⊢[PRAAx] distanceBounded (observation f u p P D N x) (naturalPoint (pw P D)) (N*A) (unit t) := by
  let y := data p P D x
  let g := body f u
  let v := naturalPoint (pw P D)
  have hv : Γ ⊢[PRAAx] canonical v := GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)
  have head : Γ ⊢[PRAAx] inst2 g zero y ≐ v := by
    have zero := TerminalVacuumTorusCycles.diagonal p P D (inst2 f PTm.zero x) hP hz
    exact (term_at f u p P D PTm.zero x).eqTrans
      ((GaussianRationalSyntheticDivision.qmul_congr zero hzero).eqTrans
        (GaussianReciprocalHorner.qmul_one_right _ hv))
  have tail : Γ ⊢[PRAAx] summandsBounded (shiftBody g) N y A (unit t) := by
    unfold summandsBounded at units ⊢
    unfold live at valid
    ipra_enter [index] with [hP,hp,valid,units] using
      [y,subst_data,one,rem,subst_entry,CharacterRootPhaseCutoffs.phasePrecisionFloor,
        subst_precision,GaussianCoefficientNameBounds.subst_unit]
    let S (r : PTm n) := Syn.shift r
    let j : PTm (n+1) := var 0
    let k := inst2 i (succ j) (S x)
    let Δ := lt j (S N) :: Γ.map Fm.shift
    have drop (a : PTm n) : Syn.subst (Syn.inst j)
        (Syn.subst (Syn.up (fun k : Fin n => var k.succ)) (Syn.subst (fun k : Fin n => var k.succ) a)) = S a :=
      (congrArg (Syn.subst (Syn.inst j)) (Syn.subst_up_shift (fun k : Fin n => var k.succ) a)).trans
        (Syn.subst_inst_shift j (S a))
    have active : Δ ⊢[PRAAx] lt k (S D) ⋏
        le one (rem (entry (inst2 f (succ j) (S x)) k) (S P)) := by
      ipra_elim valid at j with [index] using [Δ,S,k,j,rem,subst_entry,Syn.shift,drop,one]
    have unitAt : Δ ⊢[PRAAx] bounded (inst2 u (succ j) (S x)) (S A) one := by
      rw [← inst2_shiftBody]
      ipra_elim units at j with [index] using [Δ,S,j,Syn.shift,GaussianRationalMetric.subst_bounded,one,drop]
    have small := paid (S P) (S D) (inst2 f (succ j) (S x)) k (S t) (S p) hP active.andE₁ active.andE₂ hp
    rw [inst2_shiftBody]
    exact bound_congr (term_at f u (S p) (S P) (S D) (succ j) (S x)).eqSymm (one_mul (S A)) (.eqRefl _)
      (bounded_product_one_right (unit_positive (S t)) small unitAt)
  have small := uniform_sum_bound (shiftBody g) N y A (unit t) (unit_positive _) tail
  have read := GaussianRationalFiniteSum.sum_shift_first (Γ := Γ) g N y
  have plain : Γ ⊢[PRAAx] observation f u p P D N x ≐
      GaussianRationalHorner.qadd v (sum (shiftBody g) N y) :=
    read.eqTrans (GaussianRationalSyntheticDivision.qadd_congr head (.eqRefl _))
  change Γ ⊢[PRAAx] bounded (GaussianRationalMetric.qsub (observation f u p P D N x) v) (N*A) (unit t)
  have cancel := GaussianRationalSyntheticDivision.qadd_sub_cancel (Γ := Γ) v (sum (shiftBody g) N y)
    (GaussianRationalFiniteSum.sum_canonical _ _ _)
  exact bound_congr ((GaussianRationalSyntheticDivision.qsub_congr plain (.eqRefl v)).eqTrans cancel).eqSymm
    (.eqRefl _) (.eqRefl _) small

#print axioms normalization

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusAverage
