import IPRADerivations.Core.BinderTactics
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
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalSyntheticDivision (qone_canonical qsub_congr)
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
  refine product_congr_bounded _ _ _ _ _ ?_
  fin_cases j <;> (ipra_enter [_hi]; exact (body_at _ _ _ _ _ (var 0)).eqTrans (factor_at _ _ (var 0)).eqSymm)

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
  ipra_elim h at i with [hi, hm] using [principalRows]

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
  · ipra_branch hm0 with [hH]
    exact constant_row F H E hH ((combination_congr (factor_inactive Q i _ hm0)
      (factor_inactive Q i _ hm0) (factor_inactive Q i _ hm0)).eqTrans combination_one)
  · ipra_branch maskQ with [hq, ho, hr, hw, hDen, hp, hA, hi, hH]
    have hqI := (selected_prime Q i maskQ).andE₁
    have he := principal_read q Q A K a b i hA hi maskQ
    have f0 := factor_active Q i (entry A i) maskQ
    have f1 := factor_active Q i (entry B i) maskQ
    have f2 := factor_active Q i (entry C i) maskQ
    refine .orE (mask_cases q i) ?_ ?_
    · ipra_branch hmq0 with [hq, ho, hr, hw, hDen, hp, hi, hH, he, f0, f1, f2]
      have aEq := f0.eqTrans ((qsub_congr (.eqRefl _) (he.andE₂.impE hmq0)).eqTrans
        (qsub_congr (.eqRefl _) (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K))).eqSymm))
      have bEq := f1.eqTrans (table_factor_at p q m o a b zero zero den i hi)
      have cEq := f2.eqTrans (table_factor_at p q m j a b zero zero den i hi)
      have row := named_row_near_unit q o r p i a b den s hq ho hr hw hDen hp
      have near := distance_congr (combination_congr aEq bEq cEq).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) row.andE₂
      have cap := GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _ hH (le_refl _) near row.andE₁
      exact bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) cap
    · ipra_branch hmq1 with [hq, ho, hr, hw, hi, hH, hqI, he, f0, f1, f2]
      have qDiv := (selected_prime q i hmq1).andE₂
      have hj := (square_index_lookup q o r hq ho hr hw).andE₁
      have bZero := table_entry_zero p q m o a b zero zero den i hq ho hi hqI qDiv
      have cZero := table_entry_zero p q m j a b zero zero den i hq hj hi hqI qDiv
      have remove {Δ'} {x : PTm n} (e : Δ' ⊢[PRAAx] x ≐ qzero) :=
        (qsub_congr (.eqRefl _) e).eqTrans (qsub_zero_right _ qone_canonical)
      exact constant_row F H E hH
        ((combination_congr (f0.eqTrans (remove (he.andE₁.impE hmq1))) (f1.eqTrans (remove bZero))
          (f2.eqTrans (remove cZero))).eqTrans combination_one)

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
  ipra_elim h at p with [hp] using [correctionRows, subst_eulerCombination]

/-- Fold a certified bound on each actual correction slot. This covers
any three finite masked tables over the same inclusive prime range. -/
theorem correction_cap_of_rows (Q A B C H E : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hPay : Γ ⊢[PRAAx] le (num 3*succ Q*E) H) (h : Γ ⊢[PRAAx] correctionRows Q A B C H E) :
    Γ ⊢[PRAAx] bounded (eulerCombination (correction Q A) (correction Q B) (correction Q C)) (num 3) two := by
  let b := combinedBody (body 0) (body 1) (body 2)
  let x := tables Q A B C
  refine bound_congr (combined_correction Q A B C) (.eqRefl _) (.eqRefl _)
    (product_bound b (succ Q) x H E hH hPay ?_)
  unfold factorsBounded
  ipra_enter [hi] with [h] using [b, x]
  exact bound_congr (correction_body _ _ _ _ (var 0)).eqSymm (.eqRefl _) (.eqRefl _)
    (correction_rows_at _ _ _ _ _ _ (var 0) h hi)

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
  ipra_enter [hi] with [hq, ho, hr, hw, hDen, hp, hA]
    using [Q, B, C, E, ChangedLevelNamedFactorTable.subst_table, subst_squareIndex,
      NonrealEulerLocalFactorPerturbation.localBudget, CharacterCyclicRootMultiplication.cyclicProductBudget,
      CharacterRootPhaseCutoffs.productBudget, CharacterRootWrappedProduct.wrapBudget]
  exact row_bound _ _ _ _ _ _ _ _ _ _ (var 0) hq ho hr hw hDen hp hA hi

/-- A computed common accuracy sufficient for every masked row. -/
def rowStage (q m : PTm n) : PTm n :=
  GaussianRootSchedule.binaryLength (num 3*succ (q*m)*localBudget cyclicProductBudget)

theorem row_stage_pays (q m : PTm n) :
    Γ ⊢[PRAAx] le (num 3*succ (q*m)*localBudget cyclicProductBudget) (unit (rowStage q m)) :=
  (GaussianRootSchedule.binary_length_correct _).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerCorrectionCap
