import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.Fubini
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeModelGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricPrimeCoefficientMass
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDecaySchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricTotalAmplitude

/-! Bound the normalized total positive and negative amplitudes of
the original centered prime transform. The prime input is its
integer-cutoff arithmetic mass before the common scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeMass

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeModel (amplitudeScale sourceDenominator)
open CenteredGeometricPrimeModelGuard (scaledDenominator totient_positive)
open CenteredGeometricPrimeMoment (Data common hData momentScale)
open CenteredGeometricPrimeSource (primeBody sourceNeg sourcePos source_neg_at source_pos_at)
open PrimeRemainderGeometricHinge (arithmeticCoefficient hingeMatrix hinge_cell_bound packedPrimeHinge packedGrid
  packed_denominator_at packed_horizon_at packed_scale_at primeHinge lastCutoff)
open PrimeRemainderRationalHinge (originalHinge unweightedRows unweighted_row_at)
open SignedGammaGeometricAmplitudeBound (amplitudeCap)
open SignedGammaGeometricTotalAmplitude (totalAmplitude total_amplitude_cap)
open SignedGammaWindowSelection.Grid (scalarAt)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

/-- The complete original integer-cutoff arithmetic coefficient sum. -/
def arithmeticMass (data : Data) (x : PTm n) : PTm n :=
  ap2 (sumF (arithmeticCoefficient (hData data))) (succ (scalarAt (lastCutoff data.grid data.horizon) x)) x

def largePower (data : Data) (x : PTm n) : PTm n :=
  pw (scalarAt (primeHinge data.grid data.horizon zero).largeBase x) (scalarAt data.horizon x)

ipra_subst arithmeticMass [subst_scalarAt]

private theorem large_base_read {k : ℕ} (g : SignedGammaWindowSelection.Grid) (H p : PTm 1) (x : PTm k) :
    scalarAt (primeHinge g H p).largeBase x =
      pw (succ (scalarAt g.denominator x)) (pw (scalarAt g.scale x) (num 3)) := by
  simp [primeHinge, scalarAt, pw, subst_ap2, PTm.subst_num]

private theorem prime_cell (data : Data) (i j x : PTm n) (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x)) :
    let h := originalHinge data.grid data.horizon (hData data)
    Γ ⊢[PRAAx] le (inst3 (hingeMatrix h) i j x)
      (inst2 (arithmeticCoefficient (hData data)) j x*largePower data x) := by
  intro h
  let y := pairT j x
  let f := arithmeticCoefficient (hData data)
  let g := packedPrimeHinge data.grid data.horizon
  have hy : Γ ⊢[PRAAx] sndT y ≐ x := snd_pair j x
  have horizonRead : Γ ⊢[PRAAx] scalarAt h.horizon y ≐ scalarAt data.horizon x := by
    change Γ ⊢[PRAAx] scalarAt g.horizon y ≐ scalarAt data.horizon x
    rw [packed_horizon_at]
    exact Prf.eqCongr data.horizon (fun _ => hy)
  have baseRead : Γ ⊢[PRAAx] scalarAt h.largeBase y ≐ scalarAt (primeHinge data.grid data.horizon zero).largeBase x := by
    change Γ ⊢[PRAAx] scalarAt g.largeBase y ≐ scalarAt (primeHinge data.grid data.horizon zero).largeBase x
    rw [show g = primeHinge (packedGrid data.grid) g.horizon g.primePower from rfl,
      large_base_read,large_base_read,packed_denominator_at,packed_scale_at]
    exact congrAp2 powF (congrAp2 powF (.eqRefl (num 3)) (Prf.eqCongr data.grid.scale (fun _ => hy)))
      (congrSucc (Prf.eqCongr data.grid.denominator (fun _ => hy)))
  have coeffRead : Γ ⊢[PRAAx] inst2 h.weight i y ≐ inst2 f j x := by
    change Γ ⊢[PRAAx] Syn.subst ![i,y] (inst2 f (fstT (var 1)) (sndT (var 1))) ≐ inst2 f j x
    simp only [subst_inst2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_one]
    exact congrInst2 f (fst_pair j x) (snd_pair j x)
  have bound := hinge_cell_bound h i j x (le_congr (.eqRefl _) horizonRead.eqSymm hi)
  exact le_congr (.eqRefl _) (congrMul coeffRead (congrAp2 powF horizonRead baseRead)) bound

private def scaledColumn (f : PTm 2) : PTm 2 := fstT (var 1)*inst2 f (var 0) (sndT (var 1))

private theorem scaled_column_at (f : PTm 2) (i W x : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledColumn f) i (pairT W x) ≐ W*inst2 f i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT W x] (scaledColumn f) ≐ _
  simp only [scaledColumn, subst_inst2, PTm.subst_mul, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (fst_pair W x) (congrInst2 f (.eqRefl i) (snd_pair W x))

private theorem prime_prefix_le_arithmetic_sum (data : Data) (i K x : PTm n)
    (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x)) :
    let h := originalHinge data.grid data.horizon (hData data)
    Γ ⊢[PRAAx] le (ap2 (sumF (rowB (hingeMatrix h))) K (pairT i x))
      (largePower data x*ap2 (sumF (arithmeticCoefficient (hData data))) K x) := by
  intro h
  let F := hingeMatrix h
  let c := arithmeticCoefficient (hData data)
  let R := largePower data x
  have pointwise : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
    le (inst2 (rowB F) (var 0) (Syn.shift (pairT i x)))
      (inst2 (scaledColumn c) (var 0) (Syn.shift (pairT R x)))) := by
    ipra_enter [hj] with [hi] using [subst_scalarAt, R, largePower]
    let j : PTm (n+1) := var 0
    let i' := Syn.shift i
    let x' := Syn.shift x
    let D' := largePower data x'
    have cell := prime_cell data i' j x' hi
    rw [inst2_rowB]
    let Δ := lt j (Syn.shift K) :: Γ.map Fm.shift
    have re := congrInst3 (Γ := Δ) F (fst_pair i' x') (.eqRefl j) (snd_pair i' x')
    exact le_congr re.eqSymm ((mul_comm (inst2 c j x') D').eqTrans (scaled_column_at c j D' x').eqSymm) cell
  have total := sum_le_params (rowB F) (scaledColumn c) (pairT i x) (pairT R x) K pointwise
  have scaled : Γ ⊢[PRAAx] ap2 (sumF (scaledColumn c)) K (pairT R x) ≐ R*ap2 (sumF c) K x := by
    apply sum_scale_bounded
    ipra_enter [hj]
    exact scaled_column_at c (var 0) (Syn.shift R) (Syn.shift x)
  exact le_congr (.eqRefl _) scaled total

private theorem prime_row_sum (data : Data) (i x : PTm n) :
    let h := originalHinge data.grid data.horizon (hData data)
    let K := succ (scalarAt (lastCutoff data.grid data.horizon) x)
    Γ ⊢[PRAAx] inst2 (primeBody data) i x ≐ ap2 (sumF (rowB (hingeMatrix h))) K (pairT i x) := by
  intro h K
  change Γ ⊢[PRAAx] inst2 (unweightedRows h (succ (lastCutoff data.grid data.horizon))) i x ≐ _
  rw [unweighted_row_at]
  have cutoff : scalarAt (succ (lastCutoff data.grid data.horizon)) x = K := by
    simp only [K, scalarAt, PTm.subst_succ]
  rw [cutoff]
  exact oB_at (hingeMatrix h) i K x

/-- Each clipped prime row is bounded by the actual arithmetic mass
times the original common large-base power. -/
theorem prime_body_majorant (data : Data) (i x : PTm n) (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x)) :
    Γ ⊢[PRAAx] le (inst2 (primeBody data) i x) (largePower data x*arithmeticMass data x) :=
  le_congr (prime_row_sum data i x).eqSymm (.eqRefl _)
    (prime_prefix_le_arithmetic_sum data i (succ (scalarAt (lastCutoff data.grid data.horizon) x)) x hi)

/-- Read the exact prime row using any cutoff that contains the
support of its literal hinge. -/
theorem prime_body_prefix_sum (data : Data) (i K x : PTm n)
    (hK : Γ ⊢[PRAAx] le K (succ (scalarAt (lastCutoff data.grid data.horizon) x))) :
    let h := originalHinge data.grid data.horizon (hData data)
    (Γ ⊢[PRAAx] Fm.all (inst2 (rowB (hingeMatrix h)) (Syn.shift K+var 0) (Syn.shift (pairT i x)) ≐ zero)) →
    (Γ ⊢[PRAAx] inst2 (primeBody data) i x ≐ ap2 (sumF (rowB (hingeMatrix h))) K (pairT i x)) := by
  intro h zeroTail
  exact (prime_row_sum data i x).eqTrans (sum_cut_at (rowB (hingeMatrix h)) hK zeroTail)

/-- When the literal clipped row vanishes beyond its prefix, only that
prefix of the original arithmetic coefficients pays the row. -/
theorem prime_body_prefix_majorant (data : Data) (i K x : PTm n)
    (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x))
    (hK : Γ ⊢[PRAAx] le K (succ (scalarAt (lastCutoff data.grid data.horizon) x))) :
    let h := originalHinge data.grid data.horizon (hData data)
    (Γ ⊢[PRAAx] Fm.all (inst2 (rowB (hingeMatrix h)) (Syn.shift K+var 0) (Syn.shift (pairT i x)) ≐ zero)) →
    (Γ ⊢[PRAAx] le (inst2 (primeBody data) i x)
      (largePower data x*ap2 (sumF (arithmeticCoefficient (hData data))) K x)) := by
  intro h zeroTail
  exact le_congr (prime_body_prefix_sum data i K x hK zeroTail).eqSymm (.eqRefl _)
    (prime_prefix_le_arithmetic_sum data i K x hi)

/-- Bounds on the original arithmetic coefficients, the two stored
center parts, and the actual finite harmonic slope. -/
def massCaps (data : Data) (x P C : PTm n) : Fm PTm n :=
  let F := fact (scalarAt data.arithmetic.horizon x)
  let A := pw (scalarAt data.grid.scale x) (num 3)
  let S := scalarAt data.grid.denominator x
  le (arithmeticMass data x) (fact (scalarAt (lastCutoff data.grid data.horizon) x)*F*P) ⋏
    le (scalarAt data.centerNeg x+scalarAt data.centerPos x) (F*C) ⋏
    le (S*scalarAt data.logSlope x) (A*F)

ipra_subst massCaps [subst_scalarAt, fact, pw, subst_ap2]

open CenteredGeometricPrimeMoment (withHarmonicSlope stored_harmonic_slope_bounds)
open PrimeRemainderHarmonicBound (logNum)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper (block_up)

private theorem log_num_le_cutoff (M F X : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (logNum M F X) (X*F) := by
  have mesh_le : Γ ⊢[PRAAx] le M (M*X) :=
    le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hX)
  have exactLog : Γ ⊢[PRAAx] S M F+logNum M F X ≐ S (M*X) F :=
    (eq_add_of_le (S_mono F mesh_le)).eqSymm
  have extended := S_mono (Γ := Γ) F (le_add_left (M*X) M)
  have block := le_trans extended (block_up (M*X) F M)
  have difference : Γ ⊢[PRAAx] le (logNum M F X) ((M*X)*quo F (succ M)) :=
    le_of_add_le_add_right (le_congr
      ((add_comm _ _).eqTrans exactLog).eqSymm (add_comm _ _) block)
  have quotient : Γ ⊢[PRAAx] le (M*quo F (succ M)) F :=
    le_trans (mul_le_mul_right (quo F (succ M)) (le_succ_self M))
      (Division.mul_quo_le (.eqRefl (succ M)))
  exact le_trans difference (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left X quotient))

/-- The arithmetic mass of the actual clipped source is bounded on its
original factorial denominator by twice the cutoff plus eight. -/
theorem arithmetic_mass_cap (data : Data) (x : PTm n)
    (hX : Γ ⊢[PRAAx] le one (scalarAt (lastCutoff data.grid data.horizon) x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*scalarAt (lastCutoff data.grid data.horizon) x)
      (scalarAt data.arithmetic.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*
      pw two (two*(two*scalarAt (lastCutoff data.grid data.horizon) x)))
      (scalarAt data.arithmetic.horizon x)) :
    let X := scalarAt (lastCutoff data.grid data.horizon) x
    let F := fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] le (arithmeticMass data x) (fact X*F*(two*(X+num 4))) := by
  intro X F
  let M := scalarAt data.arithmetic.mesh x
  have mass : Γ ⊢[PRAAx] le (arithmeticMass data x)
      (two*fact X*(logNum M F X+num 4*F)) :=
    GeometricPrimeCoefficientMass.coefficient_mass_bound (hData data) x hX hM hL hCheb
  have pay := mul_le_mul_left (two*fact X) (add_le_add_right (num 4*F) (log_num_le_cutoff M F X hX))
  exact le_trans mass (le_congr (.eqRefl _) (by ipra_ring) pay)

/-- Supply the arithmetic and slope caps for the original harmonic
source, leaving the bound on the sampled center on its own denominator. -/
theorem mass_caps_for_harmonic_source (data : Data) (x C : PTm n)
    (hX : Γ ⊢[PRAAx] le one (scalarAt (lastCutoff data.grid data.horizon) x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*scalarAt (lastCutoff data.grid data.horizon) x)
      (scalarAt data.arithmetic.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*
      pw two (two*(two*scalarAt (lastCutoff data.grid data.horizon) x)))
      (scalarAt data.arithmetic.horizon x))
    (hSlope : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*succ (scalarAt data.grid.denominator x))
      (scalarAt data.arithmetic.horizon x))
    (center : Γ ⊢[PRAAx] le (scalarAt data.centerNeg x+scalarAt data.centerPos x)
      (fact (scalarAt data.arithmetic.horizon x)*C)) :
    Γ ⊢[PRAAx] massCaps (withHarmonicSlope data) x
      (two*(scalarAt (lastCutoff data.grid data.horizon) x+num 4)) C :=
  .andI (arithmetic_mass_cap data x hX hM hL hCheb)
    (.andI center (stored_harmonic_slope_bounds data x hM hSlope).andE₂)

/-- An arithmetic coefficient cap independent of the coarse denominator
when the geometric scan has at most `S*T` rows. -/
def primeMassCap (a T : PTm n) : PTm n :=
  two*(pw (num 9) (pw a (num 3)*T)+num 4)

theorem uniform_mass_caps_for_harmonic_source (data : Data) (x T C : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*
      pw two (two*(two*pw (num 9) (pw (scalarAt data.grid.scale x) (num 3)*T))))
      (scalarAt data.arithmetic.horizon x))
    (hSlope : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*succ (scalarAt data.grid.denominator x))
      (scalarAt data.arithmetic.horizon x))
    (center : Γ ⊢[PRAAx] le (scalarAt data.centerNeg x+scalarAt data.centerPos x)
      (fact (scalarAt data.arithmetic.horizon x)*C)) :
    Γ ⊢[PRAAx] massCaps (withHarmonicSlope data) x (primeMassCap (scalarAt data.grid.scale x) T) C := by
  let A := pw (scalarAt data.grid.scale x) (num 3)
  let X := scalarAt (lastCutoff data.grid data.horizon) x
  let B := pw (num 9) (A*T)
  let M := scalarAt data.arithmetic.mesh x
  let L := scalarAt data.arithmetic.horizon x
  let F := fact L
  have cutoffPos : Γ ⊢[PRAAx] le one X := by
    have floor : Γ ⊢[PRAAx] le (scalarAt data.grid.denominator x*zero) (A*scalarAt data.horizon x) :=
      le_congr (by ipra_ring) (.eqRefl _) (zero_le _)
    exact le_congr (pw_zero two) (.eqRefl _)
      (PrimeRemainderDecaySchedule.last_cutoff_ge_dyadic data.grid data.horizon zero x hS floor)
  have cutoff : Γ ⊢[PRAAx] le X B :=
    PrimeRemainderDecaySchedule.last_cutoff_le_power data.grid data.horizon (A*T) x hS
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left A hN))
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have exponent : Γ ⊢[PRAAx] le X (two*(two*B)) :=
    le_trans cutoff (le_trans
      (le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B h2))
      (le_congr (one_mul (two*B)) (.eqRefl _) (mul_le_mul_right (two*B) h2)))
  have meshRoom : Γ ⊢[PRAAx] le (M*X) L :=
    le_trans (mul_le_mul_left M (le_trans (le_succ_self X)
      (le_trans (RationalClosure.succ_le_two_pow X) (pw_le_pw_exp h2 exponent)))) hCheb
  have chebRoom : Γ ⊢[PRAAx] le (M*pw two (two*(two*X))) L :=
    le_trans (mul_le_mul_left M (pw_le_pw_exp h2 (mul_le_mul_left two (mul_le_mul_left two cutoff)))) hCheb
  have caps := mass_caps_for_harmonic_source data x C cutoffPos hM meshRoom chebRoom hSlope center
  have widened := le_trans caps.andE₁ (mul_le_mul_left (fact X*F)
    (mul_le_mul_left two (add_le_add_right (num 4) cutoff)))
  exact .andI widened caps.andE₂

/-- The two literal centered source columns share the original denominator and cap. -/
theorem source_pair_cap (data : Data) (i x T P C : PTm n)
    (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x))
    (hN : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (caps : Γ ⊢[PRAAx] massCaps data x P C) :
    let A := pw (scalarAt data.grid.scale x) (num 3)
    Γ ⊢[PRAAx] le (inst2 (sourcePos data+sourceNeg data) i x)
      (sourceDenominator data x*(P+C+A*T)) := by
  intro A
  let F := fact (scalarAt data.arithmetic.horizon x)
  let S := scalarAt data.grid.denominator x
  let N := scalarAt data.horizon x
  let L := scalarAt data.logSlope x
  let B := common data x
  let Q := phi (scalarAt data.arithmetic.modulus x)
  let m := scalarAt data.centerNeg x
  let p := scalarAt data.centerPos x
  let Z := inst2 (primeBody data) i x
  have hQ : Γ ⊢[PRAAx] le one Q := totient_positive _ hq
  let G := largePower data x
  let F₀ := fact (scalarAt (lastCutoff data.grid data.horizon) x)
  have commonRead : B = F₀*G := rfl
  have prime : Γ ⊢[PRAAx] le Z (B*F*P) := le_trans (prime_body_majorant data i x hi)
    (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] G*(F₀*F*P) ≐ B*F*P from by rw [commonRead]; ipra_ring)
      (mul_le_mul_left G caps.andE₁))
  have linear : Γ ⊢[PRAAx] le (L*i) (F*(A*T)) := le_trans
    (mul_le_mul_left L (le_trans hi hN))
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right T caps.andE₂.andE₂))
  have scaledLinear : Γ ⊢[PRAAx] le (B*(L*i)) (B*Q*(F*(A*T))) :=
    le_trans (mul_le_mul_left B linear)
      (le_congr (one_mul _ ) (by ipra_ring) (mul_le_mul_right (B*(F*(A*T))) hQ))
  have paid := add_le_add₂
    (add_le_add₂ (mul_le_mul_left Q prime) (mul_le_mul_left (B*Q) caps.andE₂.andE₁)) scaledLinear
  have exactRow : Γ ⊢[PRAAx] inst2 (sourcePos data+sourceNeg data) i x ≐
      (Q*Z+B*Q*(m+p))+B*(L*i) := by
    simp only [inst2, PTm.subst_add]
    change Γ ⊢[PRAAx] inst2 (sourcePos data) i x+inst2 (sourceNeg data) i x ≐ _
    have rawPos : Γ ⊢[PRAAx] inst2 (sourcePos data) i x ≐ Q*Z+B*Q*m := source_pos_at data i x
    have rawNeg : Γ ⊢[PRAAx] inst2 (sourceNeg data) i x ≐ B*(L*i+Q*p) := source_neg_at data i x
    exact (congrAdd rawPos rawNeg).eqTrans (by ipra_ring)
  have group : Γ ⊢[PRAAx] Q*(B*F*P)+B*Q*(F*C)+B*Q*(F*(A*T)) ≐
      sourceDenominator data x*(P+C+A*T) := by
    change Γ ⊢[PRAAx] _ ≐ (B*Q*F)*(P+C+A*T)
    ipra_ring
  exact le_congr exactRow.eqSymm group paid

ipra_subst largePower [subst_scalarAt, pw, subst_ap2]

private theorem subst_common {m : ℕ} (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (common data x) = common data (Syn.subst σ x) := by
  change Syn.subst σ (fact (scalarAt (lastCutoff data.grid data.horizon) x)*largePower data x) =
    fact (scalarAt (lastCutoff data.grid data.horizon) (Syn.subst σ x))*largePower data (Syn.subst σ x)
  simp only [PTm.subst_mul, fact, subst_ap2, subst_scalarAt, subst_largePower, PTm.subst_zero]

private theorem subst_source_denominator {m : ℕ} (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (sourceDenominator data x) = sourceDenominator data (Syn.subst σ x) := by
  change Syn.subst σ (common data x*phi (scalarAt data.arithmetic.modulus x)*fact (scalarAt data.arithmetic.horizon x)) =
    common data (Syn.subst σ x)*phi (scalarAt data.arithmetic.modulus (Syn.subst σ x))*
      fact (scalarAt data.arithmetic.horizon (Syn.subst σ x))
  simp only [PTm.subst_mul, subst_common, phi, fact, subst_ap2, subst_scalarAt, PTm.subst_zero]

/-- The sum of the two actual amplitudes, divided by their original
physical normalization, is bounded using only the cutoff-to-grid
ratio and the three normalized source caps. -/
def sourceMassRows (data : Data) (x B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (scalarAt data.horizon x)) ⟶
    le (inst2 (sourcePos data+sourceNeg data) (var 0) (Syn.shift x))
      (Syn.shift (sourceDenominator data x*B)))

/-- Sum a uniform bound for the two actual source columns and clear
their geometric amplitudes at the original normalized moment scale. -/
theorem normalized_total_mass_of_rows (data : Data) (x T B : PTm n)
    (hN : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (rows : Γ ⊢[PRAAx] sourceMassRows data x B) :
    let A := pw (scalarAt data.grid.scale x) (num 3)
    let W := totalAmplitude data.grid data.horizon (sourcePos data) x+
      totalAmplitude data.grid data.horizon (sourceNeg data) x
    Γ ⊢[PRAAx] le (A*W) ((A*T*B)*scaledDenominator data x) := by
  intro A W
  let N := scalarAt data.horizon x
  let S := scalarAt data.grid.denominator x
  let f := sourcePos data
  let g := sourceNeg data
  let V := sourceDenominator data x
  let D := amplitudeScale data x
  let Ps := ap2 (sumF f) N x
  let Ms := ap2 (sumF g) N x
  have sums := sum_le_uniform_bound (f+g) rows
  have sumsRead : Γ ⊢[PRAAx] ap2 (sumF (f+g)) N x ≐ Ps+Ms := sum_add f g N x
  have separate : Γ ⊢[PRAAx] le (Ps+Ms) (N*(V*B)) := le_congr sumsRead (.eqRefl _) sums
  have weights := add_le_add₂ (total_amplitude_cap (Γ := Γ) data.grid data.horizon f x)
    (total_amplitude_cap data.grid data.horizon g x)
  have grouped : Γ ⊢[PRAAx] amplitudeCap data.grid data.horizon x Ps+
      amplitudeCap data.grid data.horizon x Ms ≐ D*(Ps+Ms) := by
    unfold amplitudeCap D amplitudeScale momentScale
    ipra_ring
  have raw : Γ ⊢[PRAAx] le W (D*(N*(V*B))) :=
    le_trans (le_congr (.eqRefl W) grouped weights) (mul_le_mul_left D separate)
  have widened : Γ ⊢[PRAAx] le N (succ S*T) :=
    le_trans hN (mul_le_mul_right T (le_succ_self S))
  have volume := mul_le_mul_left A (mul_le_mul_left D (mul_le_mul_right (V*B) widened))
  have regroup : Γ ⊢[PRAAx] A*(D*((succ S*T)*(V*B))) ≐ (A*T*B)*scaledDenominator data x := by
    change Γ ⊢[PRAAx] _ ≐ (A*T*B)*(succ S*(D*V))
    ipra_ring
  exact le_congr (.eqRefl _) regroup (le_trans (mul_le_mul_left A raw) volume)

theorem normalized_total_mass (data : Data) (x T P C : PTm n)
    (hN : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (caps : Γ ⊢[PRAAx] massCaps data x P C) :
    let A := pw (scalarAt data.grid.scale x) (num 3)
    let W := totalAmplitude data.grid data.horizon (sourcePos data) x+
      totalAmplitude data.grid data.horizon (sourceNeg data) x
    Γ ⊢[PRAAx] le (A*W) ((A*T*(P+C+A*T))*scaledDenominator data x) := by
  intro A W
  apply normalized_total_mass_of_rows data x T (P+C+A*T) hN
  ipra_enter [hi] with [hN,hq,caps] using [sourceMassRows, A, subst_scalarAt, subst_source_denominator]
  exact source_pair_cap data (var 0) (Syn.shift x) (Syn.shift T) (Syn.shift P) (Syn.shift C)
    (le_of_lt hi) hN hq caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeMass
