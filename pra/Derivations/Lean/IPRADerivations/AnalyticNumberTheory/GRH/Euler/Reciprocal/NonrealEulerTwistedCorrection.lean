import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerTwistedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalFactorialNamedClock

/-! The three finite corrections at a real abscissa and ordinates 0,
t and 2t. The common weight clock is the original named character
clock. The principal phase clocks are independent of that choice. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerTwistedCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP_of_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open GaussianRationalHorner (qzero ofGaussian_canonical)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalSyntheticDivision (qsub_congr qone_canonical)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianEulerCorrection (correction factor factor_active factor_inactive mask_cases)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open NonrealEulerCorrectionCap (correctionRows correction_cap_of_rows selected_prime combination_congr combination_one
  constant_row commonWeightClock subst_commonWeightClock subst_squareIndex)
open NonrealEulerCenterPayment (eulerCombination)
open NonrealEulerTwistedFactors (rowBudget)
open NonrealEulerRetainedFactorRows (principalFactor)
open ChangedLevelPrimeMask (mask)
open ChangedLevelNamedFactorTable (namedSample table_factor_at table_entry_zero)
open ChangedLevelEulerFactorName (name_at_literal_factor)
open GeneratedExponentTables (count)
open GeneratedCharacterSquare (squareSourceDigit squareIndex square_index_lookup)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedCharacterDyadicRadius (phaseClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principalSquare (q o : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶ le (squareSourceDigit (Syn.shift q) (Syn.shift o) (var 0)) one)
ipra_subst principalSquare [subst_lt,subst_le,GeneratedCharacterSquare.subst_squareSourceDigit,
  Syn.subst_shift,Syn.shift_subst,one,PTm.subst_zero,PTm.subst_succ]

def squareBranch (principal : Bool) (q o j : PTm n) : Fm PTm n :=
  if principal then principalSquare q o else lt j q ⋏ lt one (squareSourceDigit q o j)

theorem subst_squareBranch {k : ℕ} (σ : Fin n → PTm k) (pr : Bool) (q o j : PTm n) :
    (squareBranch pr q o j).subst σ = squareBranch pr (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ j) := by
  cases pr <;> simp only [squareBranch,Bool.false_eq_true,if_false,if_true,subst_principalSquare,
    Fm.subst_and,subst_lt,GeneratedCharacterSquare.subst_squareSourceDigit,one,PTm.subst_succ,PTm.subst_zero]

def third (principal : Bool) (P q m o K p₂ a b u v D : PTm n) : PTm n :=
  if principal then PrincipalPrimeFactorTable.table q m K p₂ a b (two*u) (two*v) D
  else ChangedLevelNamedFactorTable.table P q m (squareIndex q o) a b (two*u) (two*v) D

theorem subst_third {k : ℕ} (σ : Fin n → PTm k) (pr : Bool) (P q m o K p₂ a b u v D : PTm n) :
    Syn.subst σ (third pr P q m o K p₂ a b u v D) =
      third pr (Syn.subst σ P) (Syn.subst σ q) (Syn.subst σ m) (Syn.subst σ o) (Syn.subst σ K)
        (Syn.subst σ p₂) (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ u) (Syn.subst σ v) (Syn.subst σ D) := by
  cases pr <;> simp only [third,Bool.false_eq_true,if_false,if_true,ChangedLevelNamedFactorTable.subst_table,
    PrincipalPrimeFactorTable.subst_table,subst_squareIndex,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]

private theorem real_digit (q o N : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (h : Γ ⊢[PRAAx] principalSquare q o) :
    Γ ⊢[PRAAx] le (squareSourceDigit q o (rem N q)) one := by
  have rule : Γ ⊢[PRAAx] lt (rem N q) q ⟶ le (squareSourceDigit q o (rem N q)) one := by
    simpa only [principalSquare,Fm.subst_imp,subst_lt,subst_le,GeneratedCharacterSquare.subst_squareSourceDigit,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,one,PTm.subst_succ,PTm.subst_zero] using h.allE (rem N q)
  exact rule.impE (rem_lt' hq N)

private theorem third_zero (pr : Bool) (P q m o j K p₂ a b u v D i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hcase : Γ ⊢[PRAAx] squareBranch pr q o j) (hi : Γ ⊢[PRAAx] lt i (succ (q*m)))
    (hp : Γ ⊢[PRAAx] prime i) (hd : Γ ⊢[PRAAx] dvd i q) :
    Γ ⊢[PRAAx] entry (third pr P q m o K p₂ a b u v D) i ≐ qzero := by
  cases pr with
  | false =>
    exact table_entry_zero P q m (squareIndex q o) a b (two*u) (two*v) D i hq
      (square_index_lookup q o j hq ho hcase.andE₁ hcase.andE₂).andE₁ hi hp hd
  | true =>
    exact (PrincipalPrimeFactorTable.at_prime q m K p₂ a b (two*u) (two*v) D i
      (Order.le_of_lt_succ hi)).eqTrans (PrincipalPrimeFactorTable.row_zero q K p₂ a b (two*u) (two*v) D i hp hd)

private theorem fresh (pr : Bool) (s P q m o j p₂ a b u v D i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hcase : Γ ⊢[PRAAx] squareBranch pr q o j) (hi : Γ ⊢[PRAAx] lt i (succ (q*m)))
    (hN : Γ ⊢[PRAAx] le one i) (hu : Γ ⊢[PRAAx] gcd i q ≐ one) (hd : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] le (s+s+num 18) P) (h₂ : Γ ⊢[PRAAx] le (s+num 3) p₂) :
    let K := commonWeightClock P b
    let B := ChangedLevelNamedFactorTable.table P q m o a b u v D
    let C := third pr P q m o K p₂ a b u v D
    Γ ⊢[PRAAx] bounded (eulerCombination (principalFactor K i a b) (qsub qone (entry B i)) (qsub qone (entry C i)))
      (unit s+rowBudget) (unit s) := by
  intro K B C
  let p := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost P
  let c := phasePrecisionFloor p
  have later : Γ ⊢[PRAAx] le (s+s+num 18) p := le_trans hP (le_add_right _ _)
  have hc : Γ ⊢[PRAAx] le (phaseClock (s+two)) c := add_le_add_right (num 526)
    (le_congr (by ipra_ring) (.eqRefl _) later)
  have hp : Γ ⊢[PRAAx] le (s+num 3) p := le_trans (le_of_eq_add (d := s+num 15) (by ipra_ring)) later
  have read := (table_factor_at P q m o a b u v D i hi).eqTrans (name_at_literal_factor P q o i a b u v D)
  cases pr with
  | true =>
    have sec := qsub_congr (.eqRefl qone) (PrincipalPrimeFactorTable.at_prime q m K p₂ a b (two*u) (two*v) D i (Order.le_of_lt_succ hi))
    exact bound_congr (combination_congr (.eqRefl _) read sec).eqSymm (.eqRefl _) (.eqRefl _)
      (NonrealEulerTwistedFactors.principal_square_row s q o c K p p₂ i a b u v D hq ho hu
        (real_digit q o i hq hcase) hN hd hc hp h₂)
  | false =>
    have sec := (table_factor_at P q m (squareIndex q o) a b (two*u) (two*v) D i hi).eqTrans
      (name_at_literal_factor P q (squareIndex q o) i a b (two*u) (two*v) D)
    exact bound_congr (combination_congr (.eqRefl _) read sec).eqSymm (.eqRefl _) (.eqRefl _)
      (NonrealEulerTwistedFactors.retained_row s q o j c K p p i a b u v D hq ho hcase.andE₁ hcase.andE₂ hN hd hc hp hp)

private theorem at_slot (pr : Bool) (s P q m o j p₀ p₂ a b u v D d₀ i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hcase : Γ ⊢[PRAAx] squareBranch pr q o j) (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] le one d₀)
    (hP : Γ ⊢[PRAAx] le (s+s+num 18) P) (h₂ : Γ ⊢[PRAAx] le (s+num 3) p₂)
    (hi : Γ ⊢[PRAAx] lt i (succ (q*m))) :
    let Q := q*m
    let K := commonWeightClock P b
    let A := PrincipalPrimeFactorTable.table q m K p₀ a b zero zero d₀
    let B := ChangedLevelNamedFactorTable.table P q m o a b u v D
    let C := third pr P q m o K p₂ a b u v D
    Γ ⊢[PRAAx] bounded (eulerCombination (factor Q i (entry A i)) (factor Q i (entry B i)) (factor Q i (entry C i)))
      (unit s+rowBudget) (unit s) := by
  intro Q K A B C
  let F := eulerCombination (factor Q i (entry A i)) (factor Q i (entry B i)) (factor Q i (entry C i))
  refine (mask_cases Q i).orE ?_ ?_
  · exact constant_row F (unit s) rowBudget (unit_positive s) ((combination_congr
      (factor_inactive Q i _ Prf.hyp0) (factor_inactive Q i _ Prf.hyp0) (factor_inactive Q i _ Prf.hyp0)).eqTrans combination_one)
  · let Δ := (mask i Q ≐ one)::Γ
    have maskQ : Δ ⊢[PRAAx] mask i Q ≐ one := Prf.hyp0
    have prime := (selected_prime Q i maskQ).andE₁
    have fa := factor_active Q i (entry A i) maskQ
    have fb := factor_active Q i (entry B i) maskQ
    have fc := factor_active Q i (entry C i) maskQ
    have hle := Order.le_of_lt_succ hi
    refine (eq_or_ne (rem q i) zero).orE ?_ ?_
    · let Δ' := dvd i q::Δ
      have remove {x : PTm n} (e : Δ' ⊢[PRAAx] x ≐ qzero) : Δ' ⊢[PRAAx] qsub qone x ≐ qone :=
        (qsub_congr (.eqRefl _) e).eqTrans (qsub_zero_right _ qone_canonical)
      have x := PrincipalEulerRealFactorReadback.dividing_entry (Γ := Δ') q m K p₀ a b d₀ i hle.wk.wk prime.wk Prf.hyp0
      have y := table_entry_zero (Γ := Δ') P q m o a b u v D i hq.wk.wk ho.wk.wk hi.wk.wk prime.wk Prf.hyp0
      have z := third_zero (Γ := Δ') pr P q m o j K p₂ a b u v D i hq.wk.wk ho.wk.wk hcase.wk.wk hi.wk.wk prime.wk Prf.hyp0
      exact constant_row F (unit s) rowBudget (unit_positive s)
        ((combination_congr (fa.wk.eqTrans (remove x)) (fb.wk.eqTrans (remove y)) (fc.wk.eqTrans (remove z))).eqTrans combination_one)
    · let Δ' := neg (dvd i q)::Δ
      have unit := gcd_prime prime.wk (Prf.hyp0 : Δ' ⊢[PRAAx] _)
      have x := PrincipalEulerRealFactorReadback.fresh_entry (Γ := Δ') q m K p₀ a b d₀ i h₀.wk.wk hle.wk.wk prime.wk Prf.hyp0
      have ax : Δ' ⊢[PRAAx] factor Q i (entry A i) ≐ principalFactor K i a b :=
        fa.wk.eqTrans ((qsub_congr (.eqRefl _) x).eqTrans (qsub_congr (.eqRefl _)
          (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K))).eqSymm))
      have near := fresh pr s P q m o j p₂ a b u v D i hq.wk.wk ho.wk.wk hcase.wk.wk hi.wk.wk
        (le_of_lt prime.andE₁.wk) unit hD.wk.wk hP.wk.wk h₂.wk.wk
      exact bound_congr (combination_congr ax fb.wk fc.wk).eqSymm (.eqRefl _) (.eqRefl _) near

def rowStage (q m : PTm n) := binaryLength (num 3*succ (q*m)*rowBudget)

/-- A single named sampling floor bounds the actual three corrections,
for either possible square character. The independent phase p₂ is
used by the principal-square alternative. -/
theorem correction_cap (pr : Bool) (P q m o j p₀ p₂ a b u v D d₀ : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hcase : Γ ⊢[PRAAx] squareBranch pr q o j) (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] le one d₀)
    (hP : Γ ⊢[PRAAx] le (rowStage q m+rowStage q m+num 18) P)
    (h₂ : Γ ⊢[PRAAx] le (rowStage q m+num 3) p₂) :
    let Q := q*m
    let K := commonWeightClock P b
    let A := PrincipalPrimeFactorTable.table q m K p₀ a b zero zero d₀
    let B := ChangedLevelNamedFactorTable.table P q m o a b u v D
    let C := third pr P q m o K p₂ a b u v D
    Γ ⊢[PRAAx] bounded (eulerCombination (correction Q A) (correction Q B) (correction Q C)) (num 3) two := by
  intro Q K A B C
  let s := rowStage q m
  apply correction_cap_of_rows Q A B C (unit s) rowBudget (unit_positive s) (binary_length_correct _).andE₁
  refine .allI (.impI ?_)
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh (succ Q))::Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (succ (sh q*sh m)) := by
    simpa only [Δ,sh,Q,Syn.shift,PTm.subst_mul,ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh (succ Q)))
  have case' : Δ ⊢[PRAAx] squareBranch pr (sh q) (sh o) (sh j) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_squareBranch] using hcase.shift.wk
  have ho' : Δ ⊢[PRAAx] lt (sh o) (count (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,GeneratedExponentTables.subst_count] using ho.shift.wk
  have hp' : Δ ⊢[PRAAx] le (sh s+sh s+num 18) (sh P) := by
    simpa only [Δ,sh,s,Fm.shift,Syn.shift,subst_le,PTm.subst_add,PTm.subst_num] using hP.shift.wk
  have h₂' : Δ ⊢[PRAAx] le (sh s+num 3) (sh p₂) := by
    simpa only [Δ,sh,s,Fm.shift,Syn.shift,subst_le,PTm.subst_add,PTm.subst_num] using h₂.shift.wk
  have now := at_slot pr (sh s) (sh P) (sh q) (sh m) (sh o) (sh j) (sh p₀) (sh p₂) (sh a) (sh b) (sh u) (sh v) (sh D) (sh d₀) i
    (Common.pos_shift hq).wk ho' case' (Order.shift_one_le hD).wk (Order.shift_one_le h₀).wk hp' h₂' hi
  simpa only [Δ,i,sh,Q,K,A,B,C,Syn.shift,PTm.subst_mul,PrincipalPrimeFactorTable.subst_table,
    ChangedLevelNamedFactorTable.subst_table,subst_commonWeightClock,subst_third,GaussianCoefficientNameBounds.subst_unit,
    rowBudget,NonrealEulerLocalFactorPerturbation.localBudget,NonrealEulerTwistedSamples.squareBudget,
    CharacterCyclicRootMultiplication.cyclicProductBudget,CharacterRootPhaseCutoffs.productBudget,CharacterRootWrappedProduct.wrapBudget,
    PTm.subst_num,subst_ap2,two,one,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,PTm.subst_add] using now

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerTwistedCorrection
