import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussFrequency

/-! Cancellation of the actual finite theta Fourier coefficient under a
unit that fixes the additive frequency and has a separated character value. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussStabilizer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_congr_bounded sum_index_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPermutationSum (mappedBody inst2_mappedBody)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open CharacterCycleCancellation (cancellation_of_rotation)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootWrappedProduct (root_sample_bounded)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open TwistThetaGaussFrequency (frequencyBody frequencySum frequency_at native_twist_reduce)
open TwistThetaGaussPermutation (data modulus)
open TwistThetaNativeCharacterProduct (native_twist_product)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist)
open UnitResiduePermutation (mulBody mul_body_at sum_permutation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sourceBody : PTm 2 := inst2 frequencyBody (var 0) (sndT (var 1))
private def multiplier : PTm 1 := fstT (var 0)
private def level : PTm 1 := inst1 modulus (sndT (var 0))
private def rotatedBody : PTm 2 := mappedBody sourceBody (mulBody multiplier level)

private theorem source_at (i u x : PTm n) :
    Γ ⊢[PRAAx] inst2 sourceBody i (pairT u x) ≐ inst2 frequencyBody i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT u x] (inst2 frequencyBody (var 0) (sndT (var 1))) ≐ _
  simp only [subst_inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 frequencyBody (.eqRefl i) (snd_pair u x)

private theorem multiplier_at (u x : PTm n) : Γ ⊢[PRAAx] inst1 multiplier (pairT u x) ≐ u := by
  simp only [multiplier, inst1, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp

private theorem level_at (q o d c p k u : PTm n) :
    Γ ⊢[PRAAx] inst1 level (pairT u (data q o d c p k)) ≐ q*d := by
  simp only [level, modulus, inst1, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp using [data]

private theorem rotated_at (q o d c p k u i : PTm n) :
    let x := data q o d c p k
    Γ ⊢[PRAAx] inst2 rotatedBody i (pairT u x) ≐ inst2 frequencyBody (rem (u*i) (q*d)) x := by
  intro x
  rw [rotatedBody, inst2_mappedBody, mul_body_at]
  have index := congrAp2 (Γ := Γ) remF (congrMul (multiplier_at u x) (.eqRefl i)) (level_at q o d c p k u)
  exact (congrInst2 sourceBody index (.eqRefl _)).eqTrans (source_at (rem (u*i) (q*d)) u x)

private theorem rotation_sum (q o d c p k u : PTm n)
    (hP : Γ ⊢[PRAAx] le two (q*d)) (hu : Γ ⊢[PRAAx] gcd u (q*d) ≐ one) :
    let x := pairT u (data q o d c p k)
    Γ ⊢[PRAAx] sum rotatedBody (q*d) x ≐ sum sourceBody (q*d) x := by
  intro x
  have hmod := level_at (Γ := Γ) q o d c p k u
  have hmul := multiplier_at (Γ := Γ) u (data q o d c p k)
  have cg : Γ ⊢[PRAAx] gcd (inst1 multiplier x) (inst1 level x) ≐ gcd u (q*d) := by
    simpa only [inst2, LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      congrInst2 (gcd (var 0) (var 1) : PTm 2) hmul hmod
  exact (sum_index_congr rotatedBody hmod.eqSymm (.eqRefl x)).eqTrans
    ((sum_permutation sourceBody multiplier level x (le_congr (.eqRefl _) hmod.eqSymm hP) (cg.eqTrans hu)).eqTrans
      (sum_index_congr sourceBody hmod (.eqRefl x)))

private theorem source_sum (q o d c p k u : PTm n) :
    let x := data q o d c p k
    Γ ⊢[PRAAx] sum sourceBody (q*d) (pairT u x) ≐ frequencySum q o d c p k := by
  intro x
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] using [x, data, subst_pairT]
  exact source_at (var 0) (Syn.shift u) (data (Syn.shift q) (Syn.shift o) (Syn.shift d)
    (Syn.shift c) (Syn.shift p) (Syn.shift k))

/-- The literal reduced phase of a stabilized frequency is unchanged
under multiplication by the stabilizing unit. -/
theorem phase_remainder (P k u i : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (hfix : Γ ⊢[PRAAx] rem (k*u) P ≐ rem k P) :
    Γ ⊢[PRAAx] rem (k*rem (u*i) P) P ≐ rem (k*i) P := by
  exact (rem_mul_congr2 hP (.eqRefl _) (Division.rem_idempotent hP)).eqTrans
    ((congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] k*(u*i) ≐ (k*u)*i) (.eqRefl _)).eqTrans
      (rem_mul_congr2 hP hfix (.eqRefl _)))

private theorem stabilized_row (q o d c p k u i s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hu : Γ ⊢[PRAAx] gcd u (q*d) ≐ one) (hfix : Γ ⊢[PRAAx] rem (k*u) (q*d) ≐ rem k (q*d))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let x := pairT u (data q o d c p k)
    let w := nativeTwist q o d c u
    Γ ⊢[PRAAx] distanceBounded (inst2 (multiplyBody sourceBody) i (pairT w x)) (inst2 rotatedBody i x)
      (pw (num 3) (num 8)*cyclicProductBudget) (unit s) := by
  intro x w
  let P := q*d
  let f := nativeTwist q o d c i
  let z := rootSample p P (rem (k*i) P)
  let r := rem (u*i) P
  have hd' := Common.pos_of_two_le hd.andE₁
  have hP := Common.one_le_mul q d (Common.one_le_of_pos hq) (Common.one_le_of_pos hd')
  have hpos := Common.pos_of_one_le hP
  have live := (div_mod_at (x := k*i) hpos).andE₂
  have phase := root_sample_bounded p P (rem (k*i) P) hP (le_of_lt live)
  have phaseEq : Γ ⊢[PRAAx] rootSample p P (rem (k*r) P) ≐ z := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p, .eqRefl P, phase_remainder P k u i hpos hfix]
  have product := native_twist_product q o d c u i s hq ho hd hodd hu hc
  have scaled := distance_mul_left_one (unit_positive s) phase product
  have entry := (source_at (Γ := Γ) i u (data q o d c p k)).eqTrans (frequency_at q o d c p k i)
  have row := (multiply_body_at sourceBody w i x).eqTrans ((qmul_congr (.eqRefl w) entry).eqTrans
    ((qmul_associative w f z).eqSymm.eqTrans (qmul_commutative (qmul w f) z)))
  have col := (rotated_at q o d c p k u i).eqTrans ((frequency_at q o d c p k r).eqTrans
    ((qmul_congr (native_twist_reduce q o d c (u*i) hq hd').eqSymm phaseEq).eqTrans
      (qmul_commutative (nativeTwist q o d c (u*i)) z)))
  exact distance_congr row.eqSymm col.eqSymm (.eqRefl _) (.eqRefl _) scaled

/-- A separated character value at a unit stabilizer bounds the original
finite Fourier coefficient by the native clock error times its inverse gap. -/
theorem stabilized_frequency_bound (q o d c p k u s B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hu : Γ ⊢[PRAAx] gcd u (q*d) ≐ one) (hfix : Γ ⊢[PRAAx] rem (k*u) (q*d) ≐ rem k (q*d))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) (hB : Γ ⊢[PRAAx] le one B)
    (apart : Γ ⊢[PRAAx] lower (qsub (nativeTwist q o d c u) qone) one B) :
    Γ ⊢[PRAAx] bounded (frequencySum q o d c p k) ((q*d)*(pw (num 3) (num 8)*cyclicProductBudget)*B) (unit s) := by
  let x := pairT u (data q o d c p k)
  let w := nativeTwist q o d c u
  have hP : Γ ⊢[PRAAx] le two (q*d) :=
    le_congr (one_mul two) (.eqRefl _) (Common.mul_le_mul (Common.one_le_of_pos hq) hd.andE₁)
  have huShift : Γ.map Fm.shift ⊢[PRAAx] gcd (Syn.shift u) (Syn.shift q*Syn.shift d) ≐ one := by
    simpa only [Syn.shift, PTm.subst_mul] using Gcd.shift_coprime hu
  have errors : Γ ⊢[PRAAx] termsDistance (multiplyBody sourceBody) rotatedBody (q*d) (pairT w x) x
      (pw (num 3) (num 8)*cyclicProductBudget) (unit s) := by
    ipra_enter [_live] with [hq, ho, hd, hodd, hfix, hc] using
      [termsDistance, w, x, data, subst_nativeTwist, subst_pairT, phasePrecisionFloor, unit, cyclicProductBudget,
       CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget,
       LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, GeneratedExponentTables.subst_count,
       par, pw, subst_ap2, PTm.subst_num]
    let sh (t : PTm n) := Syn.shift t
    exact stabilized_row (sh q) (sh o) (sh d) (sh c) (sh p) (sh k) (sh u) (var 0) (sh s)
      hq ho hd hodd huShift.wk hfix hc
  exact bound_congr (source_sum q o d c p k u) (.eqRefl _) (.eqRefl _)
    (cancellation_of_rotation sourceBody rotatedBody (q*d) x x w _ (unit s) B (unit_positive s) hB
      (rotation_sum q o d c p k u hP hu) apart errors)

#print axioms stabilized_frequency_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussStabilizer
