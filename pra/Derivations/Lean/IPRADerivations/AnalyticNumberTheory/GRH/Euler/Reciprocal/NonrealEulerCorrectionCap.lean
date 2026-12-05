import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerRetainedFactorRows
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerProductFold
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerProductPerturbation

/-! The common finite Euler correction product uses the original masked
tables, with one real weight clock for all three factors. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerCorrectionCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalSyntheticDivision (qone_canonical qzero_canonical qsub_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (qone_power)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalPowerAlgebra (unit_bounded norm_one)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteProduct (qprod product_congr_bounded)
open GaussianRationalFiniteUpperProduct (factorsBounded)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerCorrection (correction factor factor_at factor_active factor_inactive mask_cases)
open ChangedLevelNamedFactorTable (table table_factor_at table_entry_zero)
open NonrealEulerCenterPayment (eulerCombination)
open NonrealEulerProductFold (combinedBody combined_body_at combined_fold subst_eulerCombination)
open NonrealEulerRetainedFactorRows (principalFactor named_row_near_unit)
open NonrealEulerLocalFactorPerturbation (localBudget)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open GeneratedExponentTables (count)
open GeneratedCharacterSquare (squareIndex squareSourceDigit square_index_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def slot (j : Fin 3) (x : PTm n) : PTm n :=
  ![fstT x,fstT (sndT x),sndT (sndT x)] j

private theorem subst_slot {k : ℕ} (σ : Fin n → PTm k) (j : Fin 3) (x : PTm n) :
    Syn.subst σ (slot j x) = slot j (Syn.subst σ x) := by
  fin_cases j <;> simp [slot,subst_fstT,subst_sndT]

private def tables (Q A B C : PTm n) : PTm n := pairT Q (pairT A (pairT B C))

ipra_subst tables

private def body (j : Fin 3) : PTm 2 :=
  factor (fstT (var 1)) (var 0) (entry (slot j (sndT (var 1))) (var 0))

private theorem slot_at (j : Fin 3) (Q A B C : PTm n) :
    Γ ⊢[PRAAx] slot j (sndT (tables Q A B C)) ≐ ![A,B,C] j := by
  have t := snd_pair (Γ := Γ) Q (pairT A (pairT B C))
  have u := (congrSnd t).eqTrans (snd_pair A (pairT B C))
  fin_cases j
  · exact (congrFst t).eqTrans (fst_pair A (pairT B C))
  · exact (congrFst u).eqTrans (fst_pair B C)
  · exact (congrSnd u).eqTrans (snd_pair B C)

private theorem body_at (j : Fin 3) (Q A B C i : PTm n) :
    Γ ⊢[PRAAx] inst2 (body j) i (tables Q A B C) ≐ factor Q i (entry (![A,B,C] j) i) := by
  simp only [body,inst2,GaussianEulerCorrection.subst_factor,subst_fstT,subst_sndT,subst_entry,subst_slot,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have read : Γ ⊢[PRAAx] fstT (tables Q A B C) ≐ Q := fst_pair Q _
  ipra_congr (factor (var 0) (var 1) (entry (var 2) (var 1)) : PTm 3)
    with [read,.eqRefl i,slot_at j Q A B C] using [GaussianEulerCorrection.subst_factor,subst_entry]

private theorem body_fold (j : Fin 3) (Q A B C : PTm n) :
    Γ ⊢[PRAAx] qprod (body j) (succ Q) (tables Q A B C) ≐ correction Q (![A,B,C] j) := by
  unfold correction
  refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let f (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  have vector : Syn.shift (![A,B,C] j) = ![f A,f B,f C] j := by
    fin_cases j <;> rfl
  have rows : Syn.shift (tables Q A B C) = tables (f Q) (f A) (f B) (f C) := subst_tables _ _ _ _ _
  have original : Syn.shift (pairT Q (![A,B,C] j)) = pairT (f Q) (![f A,f B,f C] j) := by
    change Syn.subst _ (pairT Q (![A,B,C] j)) = _
    rw [subst_pairT]
    exact congrArg (pairT (f Q)) vector
  rw [rows,original]
  exact (body_at j (f Q) (f A) (f B) (f C) i).eqTrans (factor_at _ _ i).eqSymm

theorem combination_congr {p p' q q' r r' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] eulerCombination p q r ≐ eulerCombination p' q' r' := by
  ipra_congr (eulerCombination (var 0) (var 1) (var 2) : PTm 3) with [hp,hq,hr] using [subst_eulerCombination]

private theorem correction_body (Q A B C i : PTm n) :
    Γ ⊢[PRAAx] inst2 (combinedBody (body 0) (body 1) (body 2)) i (tables Q A B C) ≐
      eulerCombination (factor Q i (entry A i)) (factor Q i (entry B i)) (factor Q i (entry C i)) := by
  rw [combined_body_at]
  exact combination_congr (body_at 0 Q A B C i) (body_at 1 Q A B C i) (body_at 2 Q A B C i)

private theorem combined_correction (Q A B C : PTm n) :
    Γ ⊢[PRAAx] qprod (combinedBody (body 0) (body 1) (body 2)) (succ Q) (tables Q A B C) ≐
      eulerCombination (correction Q A) (correction Q B) (correction Q C) :=
  (combined_fold (body 0) (body 1) (body 2) (succ Q) (tables Q A B C)).eqTrans
    (combination_congr (body_fold 0 Q A B C) (body_fold 1 Q A B C) (body_fold 2 Q A B C))

open ChangedLevelPrimeMask (mask subst_mask)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalHorner (ofGaussian_canonical)
open NonrealEulerProductPerturbation (product_bound)

theorem selected_prime (Q i : PTm n) (hm : Γ ⊢[PRAAx] mask i Q ≐ one) :
    Γ ⊢[PRAAx] prime i ⋏ dvd i Q := by
  have h : Γ ⊢[PRAAx] isP i*eqb (rem Q i) zero ≐ one := by
    simpa only [mask,inst2_e] using hm
  have hp : Γ ⊢[PRAAx] isP i ≐ one := by
    refine .orE (isP_01 i) ?_ Prf.hyp0
    exact succ_ne_zero' _ (h.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0))
  have bit := ((congrMul hp (.eqRefl (eqb (rem Q i) zero))).eqTrans (one_mul _)).eqSymm.eqTrans h
  exact .andI (prime_of_isP hp) (Common.eq_of_eqb bit)

theorem combination_one : Γ ⊢[PRAAx] eulerCombination (qone : PTm n) qone qone ≐ qone :=
  (GaussianRationalSyntheticDivision.qmul_congr (qone_power _)
    ((GaussianRationalSyntheticDivision.qmul_congr (qone_power _) (.eqRefl _)).eqTrans
      (qmul_one_right _ qone_canonical))).eqTrans (qmul_one_right _ qone_canonical)

theorem constant_row (z H E : PTm n) (hH : Γ ⊢[PRAAx] le one H) (h : Γ ⊢[PRAAx] z ≐ qone) :
    Γ ⊢[PRAAx] bounded z (H+E) H :=
  bound_congr h.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (le_refl one) hH
      (le_congr (one_mul H).eqSymm (Common.mul_one_right _).eqSymm (le_add_right _ _))
      (unit_bounded qone norm_one))

/-- The principal factor table skips primes already dividing q and
uses the literal real-axis weight at newly selected primes. -/
def principalRows (q Q A K a b : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (succ Q)) ⟶ mask (var 0) (Syn.shift Q) ≐ one ⟶
    ((mask (var 0) (Syn.shift q) ≐ one ⟶ entry (Syn.shift A) (var 0) ≐ qzero) ⋏
      (mask (var 0) (Syn.shift q) ≐ zero ⟶
        entry (Syn.shift A) (var 0) ≐ ComplexQuarticVariation.weight (Syn.shift K) (Syn.shift a) (Syn.shift b) (var 0))))

ipra_subst principalRows [subst_mask,ComplexQuarticVariation.subst_weight,
  GaussianRationalHorner.subst_qzero,Syn.subst_shift,Syn.shift_subst,
  ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem principal_read (q Q A K a b i : PTm n)
    (h : Γ ⊢[PRAAx] principalRows q Q A K a b)
    (hi : Γ ⊢[PRAAx] lt i (succ Q)) (hm : Γ ⊢[PRAAx] mask i Q ≐ one) :
    Γ ⊢[PRAAx] (mask i q ≐ one ⟶ entry A i ≐ qzero) ⋏
      (mask i q ≐ zero ⟶ entry A i ≐ ComplexQuarticVariation.weight K a b i) := by
  have read : Γ ⊢[PRAAx] lt i (succ Q) ⟶ mask i Q ≐ one ⟶
      ((mask i q ≐ one ⟶ entry A i ≐ qzero) ⋏
        (mask i q ≐ zero ⟶ entry A i ≐ ComplexQuarticVariation.weight K a b i)) := by
    simpa only [principalRows,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,subst_lt,subst_mask,
      subst_entry,ComplexQuarticVariation.subst_weight,GaussianRationalHorner.subst_qzero,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift] using h.allE i
  exact .impE (.impE read hi) hm

def commonWeightClock (p b : PTm n) : PTm n :=
  RawCharacterRealWeightAgreement.rawClock (GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost p) b

ipra_subst commonWeightClock [RawCharacterRealWeightAgreement.rawClock,
  RawCharacterRealWeightAgreement.comparisonBit,GaussianFastValueCut.subst_exponent,
  ChangedLevelEulerFactorName.subst_cost]

private theorem row_bound (q m o r p A a b den s i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q o r))
    (hDen : Γ ⊢[PRAAx] le one den) (hp : Γ ⊢[PRAAx] le (s+s+num 14) p)
    (hA : Γ ⊢[PRAAx] principalRows q (q*m) A (commonWeightClock p b) a b)
    (hi : Γ ⊢[PRAAx] lt i (succ (q*m))) :
    let B := table p q m o a b zero zero den
    let C := table p q m (squareIndex q o) a b zero zero den
    let E := localBudget cyclicProductBudget
    Γ ⊢[PRAAx] bounded (eulerCombination (factor (q*m) i (entry A i))
      (factor (q*m) i (entry B i)) (factor (q*m) i (entry C i))) (unit s+E) (unit s) := by
  let Q := q*m
  let K := commonWeightClock p b
  let j := squareIndex q o
  let B := table p q m o a b zero zero den
  let C := table p q m j a b zero zero den
  let H := unit s
  let E : PTm n := localBudget cyclicProductBudget
  let F := eulerCombination (factor Q i (entry A i)) (factor Q i (entry B i)) (factor Q i (entry C i))
  have hH := unit_positive (Γ := Γ) s
  refine .orE (mask_cases Q i) ?_ ?_
  · have e : (mask i Q ≐ zero) :: Γ ⊢[PRAAx] F ≐ qone :=
      (combination_congr (factor_inactive Q i _ Prf.hyp0) (factor_inactive Q i _ Prf.hyp0)
        (factor_inactive Q i _ Prf.hyp0)).eqTrans combination_one
    exact constant_row F H E hH.wk e
  · let Δ := (mask i Q ≐ one) :: Γ
    have maskQ : Δ ⊢[PRAAx] mask i Q ≐ one := Prf.hyp0
    have hqI := (selected_prime Q i maskQ).andE₁
    have he := principal_read q Q A K a b i hA.wk hi.wk maskQ
    have f0 := factor_active Q i (entry A i) maskQ
    have f1 := factor_active Q i (entry B i) maskQ
    have f2 := factor_active Q i (entry C i) maskQ
    refine .orE (mask_cases (Γ := Δ) q i) ?_ ?_
    · let Δ' := (mask i q ≐ zero) :: Δ
      have entryEq : Δ' ⊢[PRAAx] entry A i ≐ ComplexQuarticVariation.weight K a b i :=
        .impE he.andE₂.wk Prf.hyp0
      have aEq : Δ' ⊢[PRAAx] factor Q i (entry A i) ≐ principalFactor K i a b :=
        f0.wk.eqTrans ((qsub_congr (.eqRefl _) entryEq).eqTrans (qsub_congr (.eqRefl _)
          (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K))).eqSymm))
      have bEq := f1.wk.eqTrans (table_factor_at (Γ := Δ') p q m o a b zero zero den i hi.wk.wk)
      have cEq := f2.wk.eqTrans (table_factor_at (Γ := Δ') p q m j a b zero zero den i hi.wk.wk)
      have row := named_row_near_unit (Γ := Δ') q o r p i a b den s hq.wk.wk ho.wk.wk hr.wk.wk hw.wk.wk hDen.wk.wk hp.wk.wk
      have near := distance_congr (combination_congr aEq bEq cEq).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) row.andE₂
      have cap := GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _ hH.wk.wk (le_refl _) near row.andE₁
      exact bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) cap
    · let Δ' := (mask i q ≐ one) :: Δ
      have qDiv := (selected_prime (Γ := Δ') q i Prf.hyp0).andE₂
      have hj := (square_index_lookup (Γ := Δ') q o r hq.wk.wk ho.wk.wk hr.wk.wk hw.wk.wk).andE₁
      have aZero : Δ' ⊢[PRAAx] entry A i ≐ qzero := .impE he.andE₁.wk Prf.hyp0
      have bZero := table_entry_zero p q m o a b zero zero den i hq.wk.wk ho.wk.wk hi.wk.wk hqI.wk qDiv
      have cZero := table_entry_zero p q m j a b zero zero den i hq.wk.wk hj hi.wk.wk hqI.wk qDiv
      have remove {x : PTm n} (e : Δ' ⊢[PRAAx] x ≐ qzero) : Δ' ⊢[PRAAx] qsub qone x ≐ qone :=
        (qsub_congr (.eqRefl _) e).eqTrans (qsub_zero_right _ qone_canonical)
      exact constant_row F H E hH.wk.wk
        ((combination_congr (f0.wk.eqTrans (remove aZero)) (f1.wk.eqTrans (remove bZero))
          (f2.wk.eqTrans (remove cZero))).eqTrans combination_one)

theorem subst_squareIndex {k : ℕ} (σ : Fin n → PTm k) (q i : PTm n) :
    Syn.subst σ (squareIndex q i) = squareIndex (Syn.subst σ q) (Syn.subst σ i) := by
  simp only [squareIndex,GeneratedExponentTables.indexOfRaw,LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,
    subst_ap2,GeneratedCharacterSquare.subst_squareRaw]

/-- A per-prime bound on the actual three correction factors. The
three tables may use different samplers and ordinate clocks. -/
def correctionRows (Q A B C H E : PTm n) : Fm PTm n :=
  let p : PTm (n+1) := var 0
  let f (Z : PTm n) := factor (Syn.shift Q) p (entry (Syn.shift Z) p)
  .all (lt p (Syn.shift (succ Q)) ⟶ bounded (eulerCombination (f A) (f B) (f C))
    (Syn.shift H+Syn.shift E) (Syn.shift H))

ipra_subst correctionRows [GaussianRationalMetric.subst_bounded,subst_eulerCombination,GaussianEulerCorrection.subst_factor,
  subst_entry,subst_lt,Syn.subst_shift,Syn.shift_subst,PTm.subst_add,ConciseIPRA.PTm.subst_succ]

private theorem correction_rows_at (Q A B C H E p : PTm n)
    (h : Γ ⊢[PRAAx] correctionRows Q A B C H E) (hp : Γ ⊢[PRAAx] lt p (succ Q)) :
    Γ ⊢[PRAAx] bounded (eulerCombination (factor Q p (entry A p)) (factor Q p (entry B p))
      (factor Q p (entry C p))) (H+E) H := by
  have rule : Γ ⊢[PRAAx] lt p (succ Q) ⟶ bounded (eulerCombination (factor Q p (entry A p))
      (factor Q p (entry B p)) (factor Q p (entry C p))) (H+E) H := by
    simpa only [correctionRows,Fm.subst_imp,GaussianRationalMetric.subst_bounded,subst_eulerCombination,
      GaussianEulerCorrection.subst_factor,subst_entry,subst_lt,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,PTm.subst_add] using h.allE p
  exact rule.impE hp

/-- Fold a certified bound on each actual correction slot. This covers
any three finite masked tables over the same inclusive prime range. -/
theorem correction_cap_of_rows (Q A B C H E : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hPay : Γ ⊢[PRAAx] le (num 3*succ Q*E) H) (h : Γ ⊢[PRAAx] correctionRows Q A B C H E) :
    Γ ⊢[PRAAx] bounded (eulerCombination (correction Q A) (correction Q B) (correction Q C)) (num 3) two := by
  let b := combinedBody (body 0) (body 1) (body 2)
  let x := tables Q A B C
  have slots : Γ ⊢[PRAAx] factorsBounded b (succ Q) x (H+E) H := by
    refine .allI (.impI ?_)
    let p : PTm (n+1) := var 0
    let sh (z : PTm n) := Syn.shift z
    let Δ := lt p (sh (succ Q)) :: Γ.map Fm.shift
    have here : Δ ⊢[PRAAx] bounded
        (eulerCombination (factor (sh Q) p (entry (sh A) p)) (factor (sh Q) p (entry (sh B) p))
          (factor (sh Q) p (entry (sh C) p))) (sh (H+E)) (sh H) := by
      have h' : Δ ⊢[PRAAx] correctionRows (sh Q) (sh A) (sh B) (sh C) (sh H) (sh E) := by
        simpa only [Δ,sh,Fm.shift,Syn.shift,subst_correctionRows] using h.shift.wk
      have i' : Δ ⊢[PRAAx] lt p (succ (sh Q)) := by
        simpa only [Δ,sh,Syn.shift,ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt p (sh (succ Q)))
      simpa only [sh,Syn.shift,PTm.subst_add] using correction_rows_at _ _ _ _ _ _ p h' i'
    have read := correction_body (Γ := Δ) (sh Q) (sh A) (sh B) (sh C) p
    simpa only [Δ,p,b,x,sh,Syn.shift,subst_tables] using
      (bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) here)
  exact bound_congr (combined_correction Q A B C) (.eqRefl _) (.eqRefl _)
    (product_bound b (succ Q) x H E hH hPay slots)

/-- With a principal table at the same weight clock and the computed
square ordinal, the original three finite Euler corrections in
combination have norm at most 3/2. -/
theorem correction_cap (q m o r p A a b den s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q o r))
    (hDen : Γ ⊢[PRAAx] le one den) (hp : Γ ⊢[PRAAx] le (s+s+num 14) p)
    (hA : Γ ⊢[PRAAx] principalRows q (q*m) A (commonWeightClock p b) a b)
    (hPay : Γ ⊢[PRAAx] le (num 3*succ (q*m)*localBudget cyclicProductBudget) (unit s)) :
    let Q := q*m
    let B := table p q m o a b zero zero den
    let C := table p q m (squareIndex q o) a b zero zero den
    Γ ⊢[PRAAx] bounded (eulerCombination (correction Q A) (correction Q B) (correction Q C)) (num 3) two := by
  let Q := q*m
  let B := table p q m o a b zero zero den
  let C := table p q m (squareIndex q o) a b zero zero den
  let E : PTm n := localBudget cyclicProductBudget
  apply correction_cap_of_rows Q A B C (unit s) E (unit_positive s) hPay
  unfold correctionRows
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift (succ Q)) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := (Common.pos_shift hq).wk
  have ho' : Δ ⊢[PRAAx] lt (sh o) (count (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,GeneratedExponentTables.subst_count] using ho.shift.wk
  have hr' : Δ ⊢[PRAAx] lt (sh r) (sh q) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt] using hr.shift.wk
  have hw' : Δ ⊢[PRAAx] lt one (squareSourceDigit (sh q) (sh o) (sh r)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,GeneratedCharacterSquare.subst_squareSourceDigit,
      one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hw.shift.wk
  have hDen' : Δ ⊢[PRAAx] le one (sh den) := (Order.shift_one_le hDen).wk
  have hp' : Δ ⊢[PRAAx] le (sh s+sh s+num 14) (sh p) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_add,PTm.subst_num] using hp.shift.wk
  have hA' : Δ ⊢[PRAAx] principalRows (sh q) (sh q*sh m) (sh A) (commonWeightClock (sh p) (sh b)) (sh a) (sh b) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_principalRows,PTm.subst_mul,subst_commonWeightClock] using hA.shift.wk
  have hi : Δ ⊢[PRAAx] lt i (succ (sh q*sh m)) := by
    simpa only [Δ,sh,Q,Syn.shift,ConciseIPRA.PTm.subst_succ,PTm.subst_mul] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (succ Q)))
  have near := row_bound (sh q) (sh m) (sh o) (sh r) (sh p) (sh A) (sh a) (sh b) (sh den) (sh s) i
    hq' ho' hr' hw' hDen' hp' hA' hi
  simpa only [Δ,i,Q,B,C,E,sh,Syn.shift,PTm.subst_add,PTm.subst_mul,ChangedLevelNamedFactorTable.subst_table,
    subst_squareIndex,ConciseIPRA.PTm.subst_zero,GaussianCoefficientNameBounds.subst_unit,
    NonrealEulerLocalFactorPerturbation.localBudget,CharacterCyclicRootMultiplication.cyclicProductBudget,
    CharacterRootPhaseCutoffs.productBudget,CharacterRootWrappedProduct.wrapBudget,
    PTm.subst_num,subst_ap2,two,one,ConciseIPRA.PTm.subst_succ] using near

/-- A computed common accuracy sufficient for every masked row. -/
def rowStage (q m : PTm n) : PTm n :=
  GaussianRootSchedule.binaryLength (num 3*succ (q*m)*localBudget cyclicProductBudget)

theorem row_stage_pays (q m : PTm n) :
    Γ ⊢[PRAAx] le (num 3*succ (q*m)*localBudget cyclicProductBudget) (unit (rowStage q m)) :=
  (GaussianRootSchedule.binary_length_correct _).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerCorrectionCap
