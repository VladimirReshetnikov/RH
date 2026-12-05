import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.Fubini
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeModelGuard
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

/-- Each clipped prime row is bounded by the actual arithmetic mass
times the original common large-base power. -/
theorem prime_body_majorant (data : Data) (i x : PTm n) (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x)) :
    Γ ⊢[PRAAx] le (inst2 (primeBody data) i x) (largePower data x*arithmeticMass data x) := by
  let K := succ (scalarAt (lastCutoff data.grid data.horizon) x)
  let h := originalHinge data.grid data.horizon (hData data)
  let F := hingeMatrix h
  let c := arithmeticCoefficient (hData data)
  let R := largePower data x
  have rowEq : Γ ⊢[PRAAx] inst2 (primeBody data) i x ≐ ap2 (sumF (rowB F)) K (pairT i x) := by
    change Γ ⊢[PRAAx] inst2 (unweightedRows h (succ (lastCutoff data.grid data.horizon))) i x ≐ _
    rw [unweighted_row_at]
    have cutoff : scalarAt (succ (lastCutoff data.grid data.horizon)) x = K := by
      simp only [K, scalarAt, PTm.subst_succ]
    rw [cutoff]
    exact oB_at F i K x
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
  exact le_congr rowEq.eqSymm scaled total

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

private theorem source_pair_cap (data : Data) (i x T P C : PTm n)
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
theorem normalized_total_mass (data : Data) (x T P C : PTm n)
    (hN : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (caps : Γ ⊢[PRAAx] massCaps data x P C) :
    let A := pw (scalarAt data.grid.scale x) (num 3)
    let W := totalAmplitude data.grid data.horizon (sourcePos data) x+
      totalAmplitude data.grid data.horizon (sourceNeg data) x
    Γ ⊢[PRAAx] le (A*W) ((A*T*(P+C+A*T))*scaledDenominator data x) := by
  intro A W
  let N := scalarAt data.horizon x
  let S := scalarAt data.grid.denominator x
  let f := sourcePos data
  let g := sourceNeg data
  let V := sourceDenominator data x
  let D := amplitudeScale data x
  let B := P+C+A*T
  let Ps := ap2 (sumF f) N x
  let Ms := ap2 (sumF g) N x
  have rowBound : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 (f+g) (var 0) (Syn.shift x)) (Syn.shift (V*B))) := by
    ipra_enter [hi] with [hN,hq,caps] using [N, V, B, A, S, subst_scalarAt, subst_source_denominator]
    exact source_pair_cap data (var 0) (Syn.shift x) (Syn.shift T) (Syn.shift P) (Syn.shift C)
      (le_of_lt hi) hN hq caps
  have sums := sum_le_uniform_bound (f+g) rowBound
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeMass
