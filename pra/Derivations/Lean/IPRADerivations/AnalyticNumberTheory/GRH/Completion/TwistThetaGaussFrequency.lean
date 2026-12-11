import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussPermutation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeCharacterProduct

/-! The native Fourier coefficient at a unit frequency, multiplied by
its character value, approaches the native Gauss sum with an explicit
finite error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussFrequency

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open QSumTactics (qsum_distance_bounded)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootWrappedProduct (root_sample_bounded)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open TwistThetaGaussPermutation (data body multiplier modulus reindexedBody reindexed_at gauss_sum_unit_permutation)
open TwistThetaNativeCharacterProduct (native_twist_product)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist native_twist_period)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frequencyBody : PTm 2 :=
  let x := var 1
  let r := var 0
  let t := sndT x
  let qo := fstT t
  let dc := fstT (sndT t)
  let P := inst1 modulus x
  qmul (nativeTwist (fstT qo) (sndT qo) (fstT dc) (sndT dc) r)
    (rootSample (sndT (sndT t)) P (rem (inst1 multiplier x*r) P))

def frequencySum (q o d c p k : PTm n) : PTm n := sum frequencyBody (q*d) (data q o d c p k)

theorem frequency_at (q o d c p k r : PTm n) :
    Γ ⊢[PRAAx] inst2 frequencyBody r (data q o d c p k) ≐
      qmul (nativeTwist q o d c r) (rootSample p (q*d) (rem (k*r) (q*d))) := by
  let x := data q o d c p k
  let qo := fstT (sndT x)
  let dc := fstT (sndT (sndT x))
  have q' : Γ ⊢[PRAAx] fstT qo ≐ q := by ipra_pair_simp using [qo, x, data]
  have o' : Γ ⊢[PRAAx] sndT qo ≐ o := by ipra_pair_simp using [qo, x, data]
  have d' : Γ ⊢[PRAAx] fstT dc ≐ d := by ipra_pair_simp using [dc, x, data]
  have c' : Γ ⊢[PRAAx] sndT dc ≐ c := by ipra_pair_simp using [dc, x, data]
  have p' : Γ ⊢[PRAAx] sndT (sndT (sndT x)) ≐ p := by ipra_pair_simp using [x, data]
  have hP : Γ ⊢[PRAAx] inst1 modulus x ≐ q*d := by
    simp only [inst1, modulus, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    ipra_pair_simp using [x, data]
  have hk : Γ ⊢[PRAAx] inst1 multiplier x ≐ k := by
    simp only [inst1, multiplier, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
    ipra_pair_simp using [x, data]
  change Γ ⊢[PRAAx] inst2 frequencyBody r x ≐ _
  simp only [frequencyBody, inst2, subst_nativeTwist, subst_rootSample, subst_qmul, subst_fstT, subst_sndT,
    subst_inst1, subst_ap2, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply qmul_congr
  · ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [q', o', d', c', .eqRefl r]
  · ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [p', hP, congrAp2 remF (congrMul hk (.eqRefl r)) hP]

theorem native_twist_reduce (q o d c a : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] nativeTwist q o d c a ≐ nativeTwist q o d c (rem a (q*d)) := by
  let P := q*d
  have hP := Common.pos_of_one_le (Common.one_le_mul q d (Common.one_le_of_pos hq) (Common.one_le_of_pos hd))
  have hdiv : Γ ⊢[PRAAx] a ≐ P*quo a P+rem a P := (div_mod_at hP).andE₁
  have read : Γ ⊢[PRAAx] nativeTwist q o d c a ≐ nativeTwist q o d c (P*quo a P+rem a P) := by
    ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, .eqRefl o, .eqRefl d, .eqRefl c, hdiv]
  exact read.eqTrans (native_twist_period q o d c (quo a P) (rem a P) hq hd)

private theorem frequency_term (q o d c p k r s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hk : Γ ⊢[PRAAx] gcd k (q*d) ≐ one) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let x := data q o d c p k
    let w := nativeTwist q o d c k
    Γ ⊢[PRAAx] distanceBounded (inst2 (multiplyBody frequencyBody) r (pairT w x)) (inst2 reindexedBody r x)
      (pw (num 3) (num 8)*cyclicProductBudget) (unit s) := by
  intro x w
  let P := q*d
  let f := nativeTwist q o d c r
  let z := rootSample p P (rem (k*r) P)
  have hd' := Common.pos_of_two_le hd.andE₁
  have hP := Common.one_le_mul q d (Common.one_le_of_pos hq) (Common.one_le_of_pos hd')
  have rem_lt : Γ ⊢[PRAAx] lt (rem (k*r) P) P := (div_mod_at (Common.pos_of_one_le hP)).andE₂
  have hphase := root_sample_bounded p P (rem (k*r) P) hP (le_of_lt rem_lt)
  have product := native_twist_product q o d c k r s hq ho hd hodd hk hc
  have scaled := distance_mul_left_one (unit_positive s) hphase product
  have row := (multiply_body_at (Γ := Γ) frequencyBody w r x).eqTrans
    ((qmul_congr (.eqRefl w) (frequency_at q o d c p k r)).eqTrans
      ((qmul_associative w f z).eqSymm.eqTrans (qmul_commutative (qmul w f) z)))
  have col := (reindexed_at q o d c p k r).eqTrans
    ((qmul_congr (native_twist_reduce q o d c (k*r) hq hd').eqSymm (.eqRefl z)).eqTrans
      (qmul_commutative (nativeTwist q o d c (k*r)) z))
  exact distance_congr row.eqSymm col.eqSymm (.eqRefl _) (.eqRefl _) scaled

/-- The finite Gauss multiplier identity at each unit frequency, with a
uniform explicit dyadic error for the actual native samples. -/
theorem gauss_unit_frequency (q o d c p k s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hk : Γ ⊢[PRAAx] gcd k (q*d) ≐ one) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let x := data q o d c p k
    Γ ⊢[PRAAx] distanceBounded (qmul (nativeTwist q o d c k) (frequencySum q o d c p k))
      (sum body (q*d) x) (q*d*(pw (num 3) (num 8)*cyclicProductBudget)) (unit s) := by
  intro x
  let w := nativeTwist q o d c k
  have hP : Γ ⊢[PRAAx] le two (q*d) := by
    exact le_congr (one_mul two) (.eqRefl _) (Common.mul_le_mul (Common.one_le_of_pos hq) hd.andE₁)
  have hkShift : Γ.map Fm.shift ⊢[PRAAx] gcd (Syn.shift k) (Syn.shift q*Syn.shift d) ≐ one := by
    simpa only [Syn.shift, PTm.subst_mul] using Gcd.shift_coprime hk
  have rows := qsum_distance_bounded (multiplyBody frequencyBody) reindexedBody (q*d)
    (pairT w x) x (pw (num 3) (num 8)*cyclicProductBudget) (unit s) (unit_positive s) (by
      ipra_enter [_live] with [hq, ho, hd, hodd, hc] using
        [w, x, data, subst_nativeTwist, subst_pairT, phasePrecisionFloor, unit, cyclicProductBudget,
         CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget,
         LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, GeneratedExponentTables.subst_count,
         par, pw, subst_ap2, subst_ex2, PTm.subst_num]
      let sh (t : PTm n) := Syn.shift t
      exact frequency_term (sh q) (sh o) (sh d) (sh c) (sh p) (sh k) (var 0) (sh s) hq ho hd hodd hkShift.wk hc)
  exact distance_congr (sum_multiply frequencyBody w (q*d) x) (gauss_sum_unit_permutation q o d c p k hP hk)
    (.eqRefl _) (.eqRefl _) rows

#print axioms gauss_unit_frequency

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussFrequency
