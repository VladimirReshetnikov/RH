import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Division
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.Search
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Foundations.FiniteFiberGrouping

/-! A bounded search finds a fiber whose count times the number of
possible values covers the whole finite domain. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Foundations.FiniteLargestFiber

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def indicatorMatrix (f : PTm 2) : PTm 3 :=
  eqb (Syn.subst ![var 0,var 2] f) (var 1)

private theorem indicator_at (f : PTm 2) (i j x : PTm n) :
    inst3 (indicatorMatrix f) i j x = eqb (inst2 f i x) j := by
  simp only [indicatorMatrix,inst3,inst2,subst_eqb,Syn.subst_subst,Syn.subst_var,Matrix.cons_val_one]
  congr 2
  funext k
  fin_cases k <;> simp

/-- Count the indices of a given class in the original bounded input. -/
def count (f : PTm 2) (M x j : PTm n) : PTm n :=
  inst2 (pB (indicatorMatrix f)) j (pairT M x)

ipra_subst count [subst_inst2,subst_pairT]

theorem count_at (f : PTm 2) (M x j : PTm n) :
    Γ ⊢[PRAAx] count f M x j ≐ ap2 (sumF (colB (indicatorMatrix f))) M (pairT j x) :=
  pB_at (indicatorMatrix f) j M x

def classBody (f : PTm 2) : PTm 2 := colB (indicatorMatrix f)

theorem class_body_at (f : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (classBody f) i (pairT j x) ≐ eqb (inst2 f i x) j := by
  rw [classBody,inst2_colB,indicator_at]
  exact Common.congrEqb (congrInst2 f (.eqRefl i) (snd_pair j x)) (fst_pair j x)

/-- A fiber contains at most the original number of indices. -/
theorem count_le_size (f : PTm 2) (M x j : PTm n) : Γ ⊢[PRAAx] le (count f M x j) M := by
  refine le_congr (count_at f M x j).eqSymm (Common.mul_one_right M)
    (sum_le_uniform_bound (classBody f) ?_)
  ipra_enter [_hi] using [shift_pairT]
  exact le_congr (class_body_at f (var 0) (Syn.shift j) (Syn.shift x)).eqSymm
    (.eqRefl _) (Common.eqb_le_one _ _)

/-- The primitive-recursive list of exactly the bounded indices in
the given class, in increasing order. -/
def classList (f : PTm 2) (M x j : PTm n) : PTm n :=
  Foundations.FilteredEnumerationCode.list (classBody f) M (pairT j x)

/-- A class member's position is its rank among the matching input
indices. -/
def classRank (f : PTm 2) (x j e : PTm n) : PTm n :=
  Foundations.FilteredEnumeration.rank (classBody f) e (pairT j x)

namespace ClassList

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB eqb_cases eq_of_eqb one_ne_zero)

private theorem rank_count (f : PTm 2) (M x j : PTm n) :
    Γ ⊢[PRAAx] classRank f x j M ≐ count f M x j := by
  apply Prf.eqTrans _ (count_at f M x j).eqSymm
  apply sum_congr_bounded
  ipra_enter [hi] using [shift_pairT]
  rw [inst2_sgB]
  have read := class_body_at (Γ := lt (var 0 : PTm (n+1)) (Syn.shift M) :: Γ.map Fm.shift)
    f (var 0) (Syn.shift j) (Syn.shift x)
  have sgRead := Common.congrSg read
  exact sgRead.eqTrans
    ((Foundations.FiniteFiberGrouping.sg_eqb _ _).eqTrans read.eqSymm)

theorem length_eq (f : PTm 2) (M x j : PTm n) :
    Γ ⊢[PRAAx] length (classList f M x j) ≐ count f M x j :=
  (Foundations.FilteredEnumerationCode.list_length _ _ _).eqTrans (rank_count f M x j)

theorem member (f : PTm 2) (M x j r : PTm n) (hr : Γ ⊢[PRAAx] lt r (count f M x j)) :
    let e := entry (classList f M x j) r
    Γ ⊢[PRAAx] lt e M ⋏ inst2 f e x ≐ j := by
  intro e
  have live : Γ ⊢[PRAAx] lt r (Foundations.FilteredEnumerationCode.count (classBody f) M (pairT j x)) :=
    lt_congr (.eqRefl _) (rank_count f M x j).eqSymm hr
  have m := Foundations.FilteredEnumerationCode.entry_valid (classBody f) M (pairT j x) r live
  have read := class_body_at (Γ := Γ) f e j x
  refine .andI (Foundations.FilteredEnumerationCode.entry_bound (classBody f) M (pairT j x) r live) ?_
  refine .orE (eqb_cases (inst2 f e x) j) ?_ (eq_of_eqb Prf.hyp0)
  exact .botE _ (m.wk.impE (read.wk.eqTrans Prf.hyp0))

theorem listed (f : PTm 2) (M x j e : PTm n)
    (he : Γ ⊢[PRAAx] lt e M) (hc : Γ ⊢[PRAAx] inst2 f e x ≐ j) :
    Γ ⊢[PRAAx] lt (classRank f x j e) (count f M x j) ⋏
      entry (classList f M x j) (classRank f x j e) ≐ e := by
  have nonzero : Γ ⊢[PRAAx] neg (inst2 (classBody f) e (pairT j x) ≐ zero) := by
    have read := (class_body_at (Γ := Γ) f e j x).eqTrans (eqb_of_eq hc)
    exact .impI (one_ne_zero _ (read.eqSymm.wk.eqTrans Prf.hyp0))
  have found := Foundations.FilteredEnumerationCode.listed (classBody f) M (pairT j x) e he nonzero
  exact .andI (lt_congr (.eqRefl _) (rank_count f M x j) found.andE₁) found.andE₂

theorem increasing (f : PTm 2) (M x j r s : PTm n)
    (hrs : Γ ⊢[PRAAx] lt r s) (hs : Γ ⊢[PRAAx] lt s (count f M x j)) :
    Γ ⊢[PRAAx] lt (entry (classList f M x j) r) (entry (classList f M x j) s) :=
  Foundations.FilteredEnumerationCode.increasing (classBody f) M (pairT j x) r s hrs
    (lt_congr (.eqRefl _) (rank_count f M x j).eqSymm hs)

end ClassList

private theorem row_is_one (f : PTm 2) (R x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt (inst2 f i x) R) :
    Γ ⊢[PRAAx] inst2 (oB (indicatorMatrix f)) i (pairT R x) ≐ one := by
  let v := inst2 f i x
  let a := indicatorMatrix f
  let un := (one : PTm 2)
  have each : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      inst2 (rowB a) (var 0) (Syn.shift (pairT i x)) ≐
        inst2 (dB un) (var 0) (Syn.shift (pairT v x))) := by
    refine .allI (.impI ?_)
    rw [shift_pairT,shift_pairT,inst2_rowB,inst2_dB,indicator_at]
    let j : PTm (n+1) := var 0
    let z := Syn.shift x
    let p := pairT (Syn.shift i) z
    let q := pairT (Syn.shift v) z
    let Δ := lt j (Syn.shift R) :: Γ.map Fm.shift
    have read : Δ ⊢[PRAAx] inst2 f (fstT p) (sndT p) ≐ fstT q :=
      (congrInst2 f (fst_pair _ _) (snd_pair _ _)).eqTrans
        (by
          have hyp := (fst_pair (Γ := Δ) (Syn.shift v) z).eqSymm
          simpa only [v,q,z,Syn.shift,subst_inst2] using hyp)
    have rhs : Δ ⊢[PRAAx] inst2 un j (sndT q) ≐ one := by simp [un,inst2]; exact .eqRefl _
    exact (Common.congrEqb read (.eqRefl j)).eqTrans
      (((congrMul (.eqRefl _) rhs).eqTrans (Common.mul_one_right _)).eqSymm)
  exact (oB_at a i R x).eqTrans
    ((sum_congr_bounded (rowB a) (dB un) (pairT i x) (pairT v x) R each).eqTrans
      ((sum_delta un (x := x) hi).eqTrans (by simp [un,inst2]; exact .eqRefl _)))

/-- The counts over the whole range add up to the number of original
positions, by the literal finite Fubini identity. -/
theorem class_counts_total (f : PTm 2) (M R x : PTm n)
    (range : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      lt (inst2 f (var 0) (Syn.shift x)) (Syn.shift R))) :
    Γ ⊢[PRAAx] ap2 (sumF (pB (indicatorMatrix f))) R (pairT M x) ≐ M := by
  let a := indicatorMatrix f
  have rows : Γ ⊢[PRAAx] ap2 (sumF (oB a)) M (pairT R x) ≐ M := by
    refine (sum_congr_bounded (oB a) (var 1 : PTm 2) (pairT R x) one M (.allI (.impI ?_))).eqTrans
      ((sum_const_param M one).eqTrans (Common.mul_one_right M))
    rw [shift_pairT]
    have value := row_is_one f (Syn.shift R) (Syn.shift x) (var 0) (range.allOpen.wk.impE Prf.hyp0)
    simpa only [a,inst2,Syn.shift,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,PTm.subst_zero,
      PTm.subst_succ,PTm.subst_num] using value
  exact (fubini a M R x).eqSymm.eqTrans rows

private def testBody (f : PTm 2) : PTm 2 :=
  let p := var 1
  let M := fstT p
  let R := fstT (sndT p)
  let x := sndT (sndT p)
  monus M (R*count f M x (var 0))

/-- Search for the first class at least as large as the mean fiber. -/
def selectedClass (f : PTm 2) (M R x : PTm n) : PTm n :=
  Search.mu (testBody f) R (pairT M (pairT R x))

private theorem subst_selectedClass {m : ℕ} (σ : Fin n → PTm m) (f : PTm 2) (M R x : PTm n) :
    Syn.subst σ (selectedClass f M R x) =
      selectedClass f (Syn.subst σ M) (Syn.subst σ R) (Syn.subst σ x) := by
  simp only [selectedClass,subst_ap2,subst_pairT]

private theorem test_at (f : PTm 2) (M R x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (testBody f) j (pairT M (pairT R x)) ≐ monus M (R*count f M x j) := by
  let y := pairT M (pairT R x)
  have first : Γ ⊢[PRAAx] fstT y ≐ M := fst_pair M (pairT R x)
  have rest : Γ ⊢[PRAAx] sndT y ≐ pairT R x := snd_pair M (pairT R x)
  have second : Γ ⊢[PRAAx] fstT (sndT y) ≐ R := (congrFst rest).eqTrans (fst_pair R x)
  have third : Γ ⊢[PRAAx] sndT (sndT y) ≐ x := (congrSnd rest).eqTrans (snd_pair R x)
  have body : inst2 (testBody f) j y =
      monus (fstT y) (fstT (sndT y)*count f (fstT y) (sndT (sndT y)) j) := by
    simp only [testBody,inst2,PTm.subst_monus,PTm.subst_mul,subst_count,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  have countRead : Γ ⊢[PRAAx] count f (fstT y) (sndT (sndT y)) j ≐ count f M x j :=
    congrInst2 (pB (indicatorMatrix f)) (.eqRefl j) (congrPairT first third)
  rw [body]
  exact congrMonus first (congrMul second countRead)

private theorem smaller_than_mean (f : PTm 2) (M R x j : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hR : Γ ⊢[PRAAx] le one R)
    (miss : Γ ⊢[PRAAx] neg (inst2 (testBody f) j (pairT M (pairT R x)) ≐ zero)) :
    Γ ⊢[PRAAx] le (count f M x j) (quo (pred M) R) := by
  let C := count f M x j
  have strict : Γ ⊢[PRAAx] lt (R*C) M := by
    refine .orE (lt_or_le (R*C) M) Prf.hyp0 ?_
    exact .botE _ (.impE miss.wk ((test_at f M R x j).eqTrans Prf.hyp0))
  exact Division.le_quo_of_mul_le (Common.pos_of_one_le hR)
    (Common.le_of_lt_succ (lt_congr (.eqRefl _) (Common.pos_of_one_le hM) strict))

/-- At least one fiber has count times the number of classes at least
the size of the entire original domain. -/
theorem selected_class_count (f : PTm 2) (M R x : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hR : Γ ⊢[PRAAx] le one R)
    (range : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      lt (inst2 f (var 0) (Syn.shift x)) (Syn.shift R))) :
    let j := selectedClass f M R x
    Γ ⊢[PRAAx] lt j R ⋏ le M (R*count f M x j) := by
  intro j
  have found : Γ ⊢[PRAAx] lt j R := by
    refine .orE (lt_or_le j R) Prf.hyp0 ?_
    let Δ := le R j :: Γ
    let bound := quo (pred M) R
    let a := indicatorMatrix f
    have none : Δ ⊢[PRAAx] le R j := Prf.hyp0
    have every : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
        le (inst2 (pB a) (var 0) (Syn.shift (pairT M x))) (Syn.shift bound)) := by
      refine .allI (.impI ?_)
      have noPick : Δ.map Fm.shift ⊢[PRAAx] le (Syn.shift R)
          (selectedClass f (Syn.shift M) (Syn.shift R) (Syn.shift x)) := by
        simpa only [j,Fm.shift,Syn.shift,subst_le,subst_selectedClass] using none.shift
      let Θ := lt (var 0 : PTm (n+1)) (Syn.shift R) :: Δ.map Fm.shift
      have earlier : Θ ⊢[PRAAx] lt (var 0) (selectedClass f (Syn.shift M) (Syn.shift R) (Syn.shift x)) :=
        lt_of_lt_of_le Prf.hyp0 noPick.wk
      have miss := Search.search_minimal (f := testBody f) earlier
      have loM : Δ.map Fm.shift ⊢[PRAAx] le one (Syn.shift M) := Order.shift_one_le hM.wk
      have loR : Δ.map Fm.shift ⊢[PRAAx] le one (Syn.shift R) := Order.shift_one_le hR.wk
      simpa only [a,count,bound,Syn.shift,subst_pairT,subst_ap2,PTm.subst_pred] using
        (smaller_than_mean f (Syn.shift M) (Syn.shift R) (Syn.shift x) (var 0) loM.wk loR.wk miss)
    have upper := sum_le_uniform_bound (pB a) every
    have total : Δ ⊢[PRAAx] le M (R*bound) :=
      le_congr (class_counts_total f M R x range).wk (.eqRefl _) upper
    have cap : Δ ⊢[PRAAx] le (R*bound) (pred M) :=
      Division.mul_quo_le (x := pred M) (Common.pos_of_one_le hR.wk)
    have tooSmall : Δ ⊢[PRAAx] lt (pred M) M := le_congr (.eqRefl _)
      (Common.pos_of_one_le hM.wk).eqSymm (le_refl _)
    exact le_lt_absurd _ (le_trans total cap) tooSmall
  have read := (Search.search_spec (Γ := Γ) (f := testBody f) R j (pairT M (pairT R x))).andE₂.andE₁.impE found
  exact .andI found ((test_at f M R x j).eqSymm.eqTrans read)

end LeanProofs.IPRA.Foundations.FiniteLargestFiber

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteLargestFiber
export LeanProofs.IPRA.Foundations.FiniteLargestFiber
  (count subst_count count_at classBody class_body_at count_le_size classList classRank
   class_counts_total selectedClass selected_class_count)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteLargestFiber

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteLargestFiber.ClassList
export LeanProofs.IPRA.Foundations.FiniteLargestFiber.ClassList
  (length_eq member listed increasing)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteLargestFiber.ClassList
