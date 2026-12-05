import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerTwistedCorrection

/-! The three-factor bound for the principal character itself. The
finite prime tables use a common real weight clock and independent
phase precisions at the ordinates 0, t and 2t. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerTwistedCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (qone qone_bounded bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qone_canonical)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianEulerCorrection (correction factor factor_active factor_inactive mask_cases)
open GaussianRootSchedule (binary_length_correct)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open ChangedLevelPrimeMask (mask)
open NonrealEulerCenterPayment (eulerCombination)
open NonrealEulerCorrectionCap (correction_cap_of_rows selected_prime combination_congr combination_one constant_row)
open NonrealEulerTwistedFactors (rowBudget)
open NonrealEulerTwistedCorrection (rowStage)
open NonrealEulerRetainedFactorRows (principalFactor)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open PrincipalPrimeFactorTable (table at_prime row_zero)
open PrincipalRightUnitArithmetic (unitDirichletRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_row (s q K p p₂ N a b u v D : PTm n) (hu : Γ ⊢[PRAAx] gcd N q ≐ one)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] le (s+num 3) p) (hp₂ : Γ ⊢[PRAAx] le (s+num 3) p₂) :
    Γ ⊢[PRAAx] bounded (eulerCombination (principalFactor K N a b)
      (qsub qone (unitDirichletRow q K p N a b u v D))
      (qsub qone (unitDirichletRow q K p₂ N a b (two*u) (two*v) D))) (unit s+rowBudget) (unit s) := by
  let B := unit (s+two)
  have oneBound : Γ ⊢[PRAAx] bounded qone (B+one) B := bounded_radius_mono _ _ _ _ _ (le_refl one) (unit_positive _)
    (le_congr (one_mul _).eqSymm (Common.mul_one_right _).eqSymm (le_add_right _ _)) qone_bounded
  have square : Γ ⊢[PRAAx] distanceBounded (qmul qone qone) qone cyclicProductBudget (unit s) :=
    distance_radius_mono_same (unit_positive s) (zero_le _) (distance_congr (qmul_one_right _ qone_canonical).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _) (distance_refl_zero qone (unit s) (unit_positive s)))
  have rows := NonrealEulerTwistedSamples.twisted s p p₂ N u v D qone qone _ hN hD hp hp₂ oneBound oneBound square
  have cap := NonrealEulerTwistedFactors.factor_cap K N a b _ _ s rows.andE₁ rows.andE₂.andE₁ rows.andE₂.andE₂
  exact bound_congr (combination_congr (.eqRefl _) (NonrealEulerTwistedFactors.principal_factor q K p N a b u v D hu).eqSymm
    (NonrealEulerTwistedFactors.principal_factor q K p₂ N a b (two*u) (two*v) D hu).eqSymm)
    (.eqRefl _) (.eqRefl _) cap

private theorem slot (s q m K p₀ p p₂ a b u v D d₀ i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hd₀ : Γ ⊢[PRAAx] le one d₀)
    (hp : Γ ⊢[PRAAx] le (s+num 3) p) (hp₂ : Γ ⊢[PRAAx] le (s+num 3) p₂)
    (hi : Γ ⊢[PRAAx] lt i (succ (q*m))) :
    let Q := q*m
    let A := table q m K p₀ a b zero zero d₀
    let B := table q m K p a b u v D
    let C := table q m K p₂ a b (two*u) (two*v) D
    Γ ⊢[PRAAx] bounded (eulerCombination (factor Q i (entry A i)) (factor Q i (entry B i))
      (factor Q i (entry C i))) (unit s+rowBudget) (unit s) := by
  intro Q A B C
  let F := eulerCombination (factor Q i (entry A i)) (factor Q i (entry B i)) (factor Q i (entry C i))
  refine (mask_cases Q i).orE ?_ ?_
  · exact constant_row F (unit s) rowBudget (unit_positive s) ((combination_congr
      (factor_inactive Q i _ Prf.hyp0) (factor_inactive Q i _ Prf.hyp0) (factor_inactive Q i _ Prf.hyp0)).eqTrans combination_one)
  · let Δ := (mask i Q ≐ one)::Γ
    have maskQ : Δ ⊢[PRAAx] mask i Q ≐ one := Prf.hyp0
    have prime := (selected_prime Q i maskQ).andE₁
    have hle := Order.le_of_lt_succ hi
    have raw (t U V d : PTm n) : Δ ⊢[PRAAx] factor Q i (entry (table q m K t a b U V d) i) ≐
        qsub qone (unitDirichletRow q K t i a b U V d) :=
      (factor_active Q i _ maskQ).eqTrans (qsub_congr (.eqRefl _) (at_prime _ _ _ _ _ _ _ _ _ _ hle.wk))
    refine (eq_or_ne (rem q i) zero).orE ?_ ?_
    · let Δ' := dvd i q::Δ
      have off (t U V d : PTm n) : Δ' ⊢[PRAAx] factor Q i (entry (table q m K t a b U V d) i) ≐ qone :=
        (raw t U V d).wk.eqTrans ((qsub_congr (.eqRefl _) (row_zero q K t a b U V d i prime.wk Prf.hyp0)).eqTrans
          (qsub_zero_right _ qone_canonical))
      exact constant_row F (unit s) rowBudget (unit_positive s) ((combination_congr (off p₀ zero zero d₀)
        (off p u v D) (off p₂ (two*u) (two*v) D)).eqTrans combination_one)
    · let Δ' := neg (dvd i q)::Δ
      have unit := gcd_prime prime.wk (Prf.hyp0 : Δ' ⊢[PRAAx] _)
      have x := PrincipalEulerRealFactorReadback.fresh_entry (Γ := Δ') q m K p₀ a b d₀ i hd₀.wk.wk hle.wk.wk prime.wk Prf.hyp0
      have ax : Δ' ⊢[PRAAx] factor Q i (entry A i) ≐ principalFactor K i a b :=
        (factor_active Q i _ maskQ.wk).eqTrans ((qsub_congr (.eqRefl _) x).eqTrans (qsub_congr (.eqRefl _)
          (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K))).eqSymm))
      exact bound_congr (combination_congr ax (raw p u v D).wk (raw p₂ (two*u) (two*v) D).wk).eqSymm
        (.eqRefl _) (.eqRefl _) (prime_row s q K p p₂ i a b u v D unit (le_of_lt prime.andE₁.wk) hD.wk.wk hp.wk.wk hp₂.wk.wk)

theorem correction_cap (q m K p₀ p p₂ a b u v D d₀ : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hd₀ : Γ ⊢[PRAAx] le one d₀)
    (hp : Γ ⊢[PRAAx] le (rowStage q m+num 3) p) (hp₂ : Γ ⊢[PRAAx] le (rowStage q m+num 3) p₂) :
    let Q := q*m
    let A := table q m K p₀ a b zero zero d₀
    let B := table q m K p a b u v D
    let C := table q m K p₂ a b (two*u) (two*v) D
    Γ ⊢[PRAAx] bounded (eulerCombination (correction Q A) (correction Q B) (correction Q C)) (num 3) two := by
  intro Q A B C
  let s := rowStage q m
  apply correction_cap_of_rows Q A B C (unit s) rowBudget (unit_positive s) (binary_length_correct _).andE₁
  refine .allI (.impI ?_)
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh (succ Q))::Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (succ (sh q*sh m)) := by
    simpa only [Δ,sh,Q,Syn.shift,PTm.subst_mul,ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh (succ Q)))
  have hp' : Δ ⊢[PRAAx] le (sh s+num 3) (sh p) := by
    simpa only [Δ,sh,s,Fm.shift,Syn.shift,subst_le,PTm.subst_add,PTm.subst_num] using hp.shift.wk
  have hp₂' : Δ ⊢[PRAAx] le (sh s+num 3) (sh p₂) := by
    simpa only [Δ,sh,s,Fm.shift,Syn.shift,subst_le,PTm.subst_add,PTm.subst_num] using hp₂.shift.wk
  have now := slot (sh s) (sh q) (sh m) (sh K) (sh p₀) (sh p) (sh p₂) (sh a) (sh b) (sh u) (sh v) (sh D) (sh d₀) i
    (Order.shift_one_le hD).wk (Order.shift_one_le hd₀).wk hp' hp₂' hi
  simpa only [Δ,i,sh,Q,A,B,C,Syn.shift,PTm.subst_mul,PrincipalPrimeFactorTable.subst_table,GaussianCoefficientNameBounds.subst_unit,
    rowBudget,NonrealEulerLocalFactorPerturbation.localBudget,NonrealEulerTwistedSamples.squareBudget,
    CharacterCyclicRootMultiplication.cyclicProductBudget,CharacterRootPhaseCutoffs.productBudget,CharacterRootWrappedProduct.wrapBudget,
    PTm.subst_num,subst_ap2,two,one,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,PTm.subst_add] using now

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerTwistedCorrection
