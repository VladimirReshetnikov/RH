import IPRADerivations.Algebra.FiniteSeries.TowerMatrixBridge
import IPRADerivations.Algebra.FiniteSeries.DilationDescent
import IPRADerivations.Algebra.FiniteSeries.NormalizedWordRead
import IPRADerivations.Algebra.FiniteSeries.RetractWordRescale

/-! # Binary-Program Packaging, Dilation Descent, and Target Reads for Tower Retraction

Packages `TowerModuleBasis.towerBaseRetract` as a binary program `towerRetractBody`
and proves the formal `DilationDescent`, `SourceMap`, `RetractWordRescale`, and
`WordRead.normalizedRead` interfaces for the ramified tower packet
`𝒜' = (ℤ/q)[Y]/(f₀(Y)^D − p U₀)` over `E = (ℤ/q)[w]/(f₀)` (with zero `GRH` imports):

- `towerRetractData`, `towerRetractBody`, `tower_retract_body_at`: parameter packing
  and evaluation for `towerBaseRetract`.
- `tower_coeff_retraction`, `tower_hom_nat_scale`: formal `coeffRetraction` and
  `homNatScale` witnesses connecting `tower_base_retraction` with the generic
  extension/retraction framework.
- `tower_word_dilation_descent`, `tower_retract_source_at`, `tower_retract_word_rescale`:
  direct instantiations of `word_dilation_descent`, `retract_source_at`, and
  `retract_word_rescale`.
- `tower_normalized_read_source_lift`, `tower_normalized_read_scaled_target`,
  `tower_e_digits_eq_cleared_scalar`: normalized word read transport across
  `tower_source_lift`, target comparison via `scaledEntry`, and full vector recovery
  in `𝒜'` of `clearedScalar` from its `0`-th `towerEDigits` coordinate.
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open MonicCoefficients (monic_unit_action)

section BinaryPackaging

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Packed 15-parameter bundle for `towerBaseRetract`. -/
def towerRetractData (q F R S Y X C N A D a S₂ U0 p k : PTm n) : PTm n :=
  let b1 := pairT (pairT q F) (pairT R S)
  let b2 := pairT (pairT Y X) (pairT C N)
  let b3 := pairT (pairT A D) (pairT a S₂)
  let b4 := pairT (pairT U0 p) k
  pairT (pairT b1 b2) (pairT b3 b4)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst towerRetractData

/-- Binary program computing `towerBaseRetract ... (var 0) k` from packed parameters `var 1`. -/
def towerRetractBody : PTm 2 :=
  let z := var 1
  let left := fstT z
  let right := sndT z
  let b1 := fstT left
  let b2 := sndT left
  let b3 := fstT right
  let b4 := sndT right
  let q := fstT (fstT b1); let F := sndT (fstT b1)
  let R := fstT (sndT b1); let S := sndT (sndT b1)
  let Y := fstT (fstT b2); let X := sndT (fstT b2)
  let C := fstT (sndT b2); let N := sndT (sndT b2)
  let A := fstT (fstT b3); let D := sndT (fstT b3)
  let a := fstT (sndT b3); let S₂ := sndT (sndT b3)
  let U0 := fstT (fstT b4); let p := sndT (fstT b4)
  let k := sndT b4
  towerBaseRetract q F R S Y X C N A D a S₂ U0 p (var 0) k

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
theorem tower_retract_body_at (q F R S Y X C N A D a S₂ U0 p c k : PTm n) :
    Γ ⊢[PRAAx] inst2 towerRetractBody c (towerRetractData q F R S Y X C N A D a S₂ U0 p k) ≐
      towerBaseRetract q F R S Y X C N A D a S₂ U0 p c k := by
  ipra_eval [towerRetractBody, towerRetractData, subst_towerBaseRetract]

end BinaryPackaging

section FormalRetraction

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem subst_up_shift_raw (t : PTm n) :
    Syn.subst (Syn.up (fun i : Fin n => var i.succ)) (Syn.subst (fun i : Fin n => var i.succ) t) =
      Syn.shift (Syn.shift t) := by
  change Syn.subst (Syn.up (fun i : Fin n => var i.succ)) (Syn.shift t) = _
  simp only [Syn.shift, Syn.subst_subst]
  rfl

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem subst_up2_shift_raw (t : PTm n) :
    Syn.subst (Syn.up (fun i : Fin (n + 1) => var i.succ))
        (Syn.subst (Syn.up (fun i : Fin n => var i.succ))
          (Syn.subst (fun i : Fin n => var i.succ) t)) =
      Syn.shift (Syn.shift (Syn.shift t)) := by
  rw [subst_up_shift_raw t]
  simp only [Syn.shift, Syn.subst_subst]
  rfl

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem subst_shift_raw (t : PTm n) :
    Syn.subst (fun i : Fin n => var i.succ) t = Syn.shift t :=
  rfl

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem subst_pw_eq {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [pw, subst_ap2]

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem subst_dvd_eq {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Fm.subst (dvd a b) σ = dvd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [dvd, Fm.subst_eq, subst_ap2, ConciseIPRA.PTm.subst_zero]

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem high_norm {m : ℕ} {Γ : List (Fm PTm m)} (N a A p k : PTm m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (Syn.shift a) (var 0) ⟶
      ap2 remF (entry (Syn.shift A) (var 0))
        (ap2 powF (Syn.shift k) (Syn.shift p)) ≐ zero)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))) := by
  rw [show Syn.shift (pw p k) = pw (Syn.shift p) (Syn.shift k) from subst_pw_eq _ p k]
  exact h

private theorem coeff_retraction_at_var
    (p k F N A D a R S R0 S0 S₂ T U0 Y X W C e : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a))
    (hfix : Γ ⊢[PRAAx] coeffScale (pw p k) a one e ≐ e) :
    let q := pw p k
    Γ ⊢[PRAAx] inst2 towerRetractBody (inst2 packedEvalBody e (packedEvalData q F R S W a))
        (towerRetractData q F R S Y X C N A D a S₂ U0 p k) ≐ e := by
  intro q
  have hret := (tower_base_retraction p k F N A D a R S R0 S0 S₂ T U0 Y X W C
    e (coeffZero q F) (coeffZero q F) (coeffZero q F) zero (coeffZero q a)
    hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root hom).1
  have h1 : Γ ⊢[PRAAx] inst2 towerRetractBody (inst2 packedEvalBody e (packedEvalData q F R S W a))
      (towerRetractData q F R S Y X C N A D a S₂ U0 p k) ≐
      towerBaseRetract q F R S Y X C N A D a S₂ U0 p (packedEval q F R S W a e) k := by
    refine (tower_retract_body_at q F R S Y X C N A D a S₂ U0 p _ k).eqTrans ?_
    have hev := monic_eval_at (Γ := Γ) q F R S W a e
    unfold towerBaseRetract
    refine entry_congr ?_ (.eqRefl zero)
    ipra_rw [hev] using [subst_towerEDigits]
  exact h1.eqTrans (hret.eqTrans hfix)

/-- Formal `coeffRetraction` witness for `(packedEvalBody, towerRetractBody)` from `E` to `𝒜'`. -/
theorem tower_coeff_retraction
    (p k F N A D a R S R0 S0 S₂ T U0 Y X W C : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a)) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffRetraction packedEvalBody towerRetractBody q a
      (packedEvalData q F R S W a) (towerRetractData q F R S Y X C N A D a S₂ U0 p k) := by
  unfold coeffRetraction
  ipra_enter [hfix] with [hp, hk, hF, hD, ha, hFD, size, haN, lead, high, hG, hR, hX, hY, hW,
    root, hom] using [subst_coeffScale, subst_inst2, subst_packedEvalData, subst_towerRetractData,
    subst_entry, subst_packedEval, subst_basis, subst_generatorRelation, subst_substitutionVector,
    subst_coeffZero, subst_coeffPower, subst_coeffAdd, subst_coeffMul, subst_coeffHom,
    subst_polyMonic, subst_weightedRoot, subst_scalarImage, subst_pw_eq, subst_dvd_eq,
    subst_up_shift_raw]
  have high' := by
    simp only [subst_shift_raw] at high
    exact high_norm (Syn.shift N) (Syn.shift a) (Syn.shift A) (Syn.shift p) (Syn.shift k) high
  exact coeff_retraction_at_var (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift N)
    (Syn.shift A) (Syn.shift D) (Syn.shift a) (Syn.shift R) (Syn.shift S)
    (Syn.shift R0) (Syn.shift S0) (Syn.shift S₂) (Syn.shift T) (Syn.shift U0)
    (Syn.shift Y) (Syn.shift X) (Syn.shift W) (Syn.shift C) (var 0)
    hp hk hF hD ha hFD size haN lead high' hG hR hX hY hW root hom hfix

private theorem hom_nat_scale_elem
    (p k F N A D a R S R0 S0 S₂ T U0 Y X W C s c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a)) :
    let q := pw p k
    let y := towerRetractData q F R S Y X C N A D a S₂ U0 p k
    Γ ⊢[PRAAx] inst2 towerRetractBody (coeffScale q F s c) y ≐
      coeffScale q a s (inst2 towerRetractBody c y) := by
  intro q y
  have hsc := (tower_base_retraction p k F N A D a R S R0 S0 S₂ T U0 Y X W C
    (coeffZero q a) c (coeffZero q F) (coeffZero q F) s (coeffZero q a)
    hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root hom).2.2.1
  have h1 := tower_retract_body_at (Γ := Γ) q F R S Y X C N A D a S₂ U0 p (coeffScale q F s c) k
  have h2 := scalar_right_congr q a s
    (tower_retract_body_at (Γ := Γ) q F R S Y X C N A D a S₂ U0 p c k)
  exact h1.eqTrans (hsc.eqTrans h2.eqSymm)

/-- Formal `homNatScale` witness for `towerRetractBody` from `𝒜'` to `E`. -/
theorem tower_hom_nat_scale
    (p k F N A D a R S R0 S0 S₂ T U0 Y X W C : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a)) :
    let q := pw p k
    Γ ⊢[PRAAx] homNatScale towerRetractBody q F q a (towerRetractData q F R S Y X C N A D a S₂ U0 p k) := by
  unfold homNatScale homScale
  ipra_enter with [hp, hk, hF, hD, ha, hFD, size, haN, lead, high, hG, hR, hX, hY, hW,
    root, hom] using [subst_coeffScale, subst_inst2, subst_towerRetractData,
    subst_entry, subst_packedEval, subst_packedEvalData, subst_basis, subst_generatorRelation,
    subst_substitutionVector, subst_coeffZero, subst_coeffPower, subst_coeffAdd, subst_coeffMul,
    subst_coeffHom, subst_polyMonic, subst_weightedRoot, subst_scalarImage, subst_pw_eq,
    subst_dvd_eq, subst_up2_shift_raw]
  have high' := by
    simp only [subst_shift_raw] at high
    exact high_norm (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift a))
      (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift k)) high
  exact hom_nat_scale_elem (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift k))
    (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift A))
    (Syn.shift (Syn.shift D)) (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift R))
    (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift R0)) (Syn.shift (Syn.shift S0))
    (Syn.shift (Syn.shift S₂)) (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift U0))
    (Syn.shift (Syn.shift Y)) (Syn.shift (Syn.shift X)) (Syn.shift (Syn.shift W))
    (Syn.shift (Syn.shift C)) (var 1) (var 0)
    hp hk hF hD ha hFD size haN lead high' hG hR hX hY hW root hom

/-- Descend a dilation witness from `𝒜'` back down to `E` using `tower_word_dilation_descent`. -/
theorem tower_word_dilation_descent
    (p k F N A D a R S R0 S0 S₂ T U0 Y X W C d L A_jet B_jet : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a))
    (fixed : Γ ⊢[PRAAx] jetScale (pw p k) a (wordLength d L) one A_jet ≐ A_jet)
    (eq : Γ ⊢[PRAAx] jetMap packedEvalBody (wordLength d L) (packedEvalData (pw p k) F R S W a) A_jet ≐
      wordDilation (pw p k) F d L p B_jet) :
    let q := pw p k
    let y := towerRetractData q F R S Y X C N A D a S₂ U0 p k
    Γ ⊢[PRAAx] A_jet ≐ wordDilation q a d L p (jetMap towerRetractBody (wordLength d L) y B_jet) :=
  word_dilation_descent packedEvalBody towerRetractBody (pw p k) a F
    (packedEvalData (pw p k) F R S W a) _ d L p A_jet B_jet
    (tower_coeff_retraction p k F N A D a R S R0 S0 S₂ T U0 Y X W C
      hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root hom)
    (tower_hom_nat_scale p k F N A D a R S R0 S0 S₂ T U0 Y X W C
      hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root hom)
    fixed eq

/-- Evaluate the extended source jet in `𝒜'` and retract its normalized entry back to `E`. -/
theorem tower_retract_source_at
    (p d L F N A D a R S R0 S0 S₂ T U0 Y X W C X0 V0 e W_pre A_src B_dst i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p (d + d)) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p (d + d)) two (weightedRoot (pw p (d + d)) zero zero) S₂ N
      (scalarImage (pw p (d + d)) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p (d + d)) F
      (substitutionVector (pw p (d + d)) F N A D (coeffScale (pw p (d + d)) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p (d + d)) F R S (basis (pw p (d + d)) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p (d + d)) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p (d + d)) F (basis (pw p (d + d)) F one)
      (coeffMul (pw p (d + d)) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p (d + d)) F R S X D ≐ coeffScale (pw p (d + d)) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p (d + d)) a R0 S0 (pw p (d + d)) F R S
      (packedEvalData (pw p (d + d)) F R S W a))
    (sum : Γ ⊢[PRAAx] jetMap packedEvalBody (wordLength d L)
      (packedEvalData (pw p (d + d)) F R S W a) A_src ≐ B_dst)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p (d + d)
    let x := packedEvalData q F R S W a
    let y := towerRetractData q F R S Y X C N A D a S₂ U0 p (d + d)
    let Ys := extendedSource p d L a R0 S0 X0 W_pre A_src
    let Ts := extendedSource p d L F R S (inst2 packedEvalBody X0 x)
      (jetMap packedEvalBody (wordLength d L) x W_pre) B_dst
    let Cf := degreeFactor q F R S (inst2 packedEvalBody X0 x) (inst2 packedEvalBody V0 x) e d
    Γ ⊢[PRAAx] inst2 towerRetractBody (coeffMul q F R S Cf (entry Ts i)) y ≐
      coeffMul q a R0 S0 (degreeFactor q a R0 S0 X0 V0 e d) (entry Ys i) := by
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have hq : Γ ⊢[PRAAx] le one (pw p (d + d)) := pw_one_le (le_trans Common.one_le_two hp) (d + d)
  exact retract_source_at packedEvalBody towerRetractBody p d L a R0 S0 F R S
    _ _ X0 V0 e W_pre A_src B_dst i hq hom
    (tower_coeff_retraction p (d + d) F N A D a R S R0 S0 S₂ T U0 Y X W C
      hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root hom)
    sum hi

/-- Rescale a word series in `𝒜'` and retract entrywise back to `E`. -/
theorem tower_retract_word_rescale
    (p d L F N A D a R S R0 S0 S₂ T U0 Y X W C Z_e A_src B_dst : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p (d + d)) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p (d + d)) two (weightedRoot (pw p (d + d)) zero zero) S₂ N
      (scalarImage (pw p (d + d)) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p (d + d)) F
      (substitutionVector (pw p (d + d)) F N A D (coeffScale (pw p (d + d)) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p (d + d)) F R S (basis (pw p (d + d)) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p (d + d)) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p (d + d)) F (basis (pw p (d + d)) F one)
      (coeffMul (pw p (d + d)) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p (d + d)) F R S X D ≐ coeffScale (pw p (d + d)) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p (d + d)) a R0 S0 (pw p (d + d)) F R S
      (packedEvalData (pw p (d + d)) F R S W a))
    (image : Γ ⊢[PRAAx] jetMap packedEvalBody (wordLength d L)
      (packedEvalData (pw p (d + d)) F R S W a) A_src ≐ B_dst) :
    let q := pw p (d + d)
    let x := packedEvalData q F R S W a
    let y := towerRetractData q F R S Y X C N A D a S₂ U0 p (d + d)
    Γ ⊢[PRAAx] jetMap towerRetractBody (wordLength d L) y
        (wordRescale q F R S d L (inst2 packedEvalBody Z_e x) B_dst) ≐
      wordRescale q a R0 S0 d L Z_e A_src := by
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have hq : Γ ⊢[PRAAx] le one (pw p (d + d)) := pw_one_le (le_trans Common.one_le_two hp) (d + d)
  exact retract_word_rescale packedEvalBody towerRetractBody (pw p (d + d)) a R0 S0 F R S
    _ _ d L Z_e A_src B_dst hq hom
    (tower_coeff_retraction p (d + d) F N A D a R S R0 S0 S₂ T U0 Y X W C
      hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root hom)
    image

end FormalRetraction

section NormalizedReadsAndRecovery

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Transport `WordRead.normalizedRead` across `TowerSourceLift.tower_source_lift`:
reading the perturbed source exponential with `Ew := towerWordResidual ...` equals reading
the unperturbed `extendedSource ... P`. -/
theorem tower_normalized_read_source_lift
    (p F G N A D I E a_deg S T U0 V S₂ d L P B W_pre j l : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a_deg ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a_deg ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a_deg N) (hA1 : Γ ⊢[PRAAx] entry A a_deg ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a_deg) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p (d + d)) F (wordLength d L) P)
    (low : Γ ⊢[PRAAx] jetVanish (pw p (d + d)) F (wordLength d L) P (wordBlock d L * two))
    (norm : Γ ⊢[PRAAx] jetAdd (pw p (d + d)) F (wordLength d L) (jetZero (pw p (d + d)) F (wordLength d L)) P ≐ P)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p (d + d)) F B two)
    (same :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI P ≐
        jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p (d + d)) F B)) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a_deg) A
    let N_jet := wordLength d L
    let Ew := towerWordResidual p q F R S S₂ N A a_deg I E G V d L P (wordTable d L q F B)
    let Y_pert := jetMul q F R S N_jet (wordTable d L q F W_pre)
      (jetExponential p (d + d) F R S X d N_jet
        (jetAdd q F N_jet (wordTable d L q F B)
          (jetAct q F R S N_jet (coeffPower q F R S X I) (wordTable d L q F Ew)))
        (quo d two))
    let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
    Γ ⊢[PRAAx] wordLow d L q F Ew two ⋏
      (WordRead.normalizedRead p D d L F R S X V Y_pert j l ≐
        WordRead.normalizedRead p D d L F R S X V Y_src j l) := by
  intro q R X N_jet Ew Y_pert Y_src
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp (d + d)
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hdv : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (LeanProofs.IPRA.Combinatorics.LegendreFact.pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := pred_rem_of_dvd p q posp posq hdv
  have lead : Γ ⊢[PRAAx] rem (entry A a_deg) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have sl := tower_source_lift p q F G N A D I E a_deg S T U0 V S₂ d L P B W_pre (d + d) (quo d two)
    hp hq hdv hpred hF hFD size hG hGI hIE haN lead high inv supp low norm other same
  exact .andI sl.andE₁ (WordRead.normalized_read_congr p D d L F R S X V Y_pert Y_src j l sl.andE₂)

/-- Combine `tower_normalized_read_source_lift` with `tower_scaled_entry_target`: if the
unperturbed source jet `Y_src` has a `scaledEntry` against `X = f₀(Y)` at word index `j`,
then the perturbed jet read matches `entry (clearedScalar p d F R S y) l` and `q · y` is integral. -/
theorem tower_normalized_read_scaled_target
    (p F G N A D I E a_deg S T U0 V S₂ d L P B W_pre y j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a_deg ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a_deg ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hA1 : Γ ⊢[PRAAx] entry A a_deg ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a_deg) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p (d + d)) F (wordLength d L) P)
    (low : Γ ⊢[PRAAx] jetVanish (pw p (d + d)) F (wordLength d L) P (wordBlock d L * two))
    (norm : Γ ⊢[PRAAx] jetAdd (pw p (d + d)) F (wordLength d L) (jetZero (pw p (d + d)) F (wordLength d L)) P ≐ P)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p (d + d)) F B two)
    (same :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI P ≐
        jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p (d + d)) F B))
    (hsc :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a_deg) A
      let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
      Γ ⊢[PRAAx] scaledEntry p (d + d) F R S X d y (entry Y_src (wordIndex d L j d))) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a_deg) A
    let N_jet := wordLength d L
    let Ew := towerWordResidual p q F R S S₂ N A a_deg I E G V d L P (wordTable d L q F B)
    let Y_pert := jetMul q F R S N_jet (wordTable d L q F W_pre)
      (jetExponential p (d + d) F R S X d N_jet
        (jetAdd q F N_jet (wordTable d L q F B)
          (jetAct q F R S N_jet (coeffPower q F R S X I) (wordTable d L q F Ew)))
        (quo d two))
    Γ ⊢[PRAAx] wordLow d L q F Ew two ⋏
      integral p (multiply (natCode q) y) ⋏
      (WordRead.normalizedRead p D d L F R S X V Y_pert j l ≐
        entry (clearedScalar p d F R S y) l) := by
  intro q R X N_jet Ew Y_pert
  let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
  have hD : Γ ⊢[PRAAx] le one D := le_trans hI (le_congr (.eqRefl I) hIE (le_add_right I E))
  have haF : Γ ⊢[PRAAx] le a_deg F := le_congr (one_mul a_deg) hFD (Common.mul_le_mul hD (le_refl a_deg))
  have haN : Γ ⊢[PRAAx] lt a_deg N := lt_of_le_of_lt haF (lt_of_le_of_lt (le_succ_self F) size)
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp (d + d)
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have hdv : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (LeanProofs.IPRA.Combinatorics.LegendreFact.pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := pred_rem_of_dvd p q posp posq hdv
  have lead : Γ ⊢[PRAAx] rem (entry A a_deg) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have sl := tower_source_lift p q F G N A D I E a_deg S T U0 V S₂ d L P B W_pre (d + d) (quo d two)
    h2p hq hdv hpred hF hFD size hG hGI hIE haN lead high inv supp low norm other same
  have hsc' := tower_scaled_entry_target p F N A D a_deg S U0 V d y
    (entry Y_src (wordIndex d L j d)) hp hd hF hD hFD size hA1 high inv hsc
  have hnr := WordRead.normalized_read_of_entry p D d L F R S X V Y_pert Y_src j l
    (clearedScalar p d F R S y) sl.andE₂ hsc'.andE₂
  exact .andI sl.andE₁ (.andI hsc'.andE₁ hnr)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem all_pos_entry_zero_at (q a D B m : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶ lt zero (var 0) ⟶
      entry (Syn.shift B) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift a)))
    (hm : Γ ⊢[PRAAx] lt (succ m) D) :
    Γ ⊢[PRAAx] entry B (succ m) ≐ coeffZero q a := by
  have h' := Prf.allE (succ m) h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_coeffZero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_zero] at h'
  exact (h'.impE hm).impE (Common.succ_le_succ (zero_le m))

omit [PackedMonicCoefficients] in
private theorem tower_e_eval_const0
    (q F R S W X a D e B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hD : Γ ⊢[PRAAx] le one D)
    (hb0 : Γ ⊢[PRAAx] entry B zero ≐ e)
    (hbt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶ lt zero (var 0) ⟶
      entry (Syn.shift B) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift a))) :
    Γ ⊢[PRAAx] towerEEval q F R S W X a D B ≐ packedEval q F R S W a e := by
  have posq := le_trans Common.one_le_two hq
  have h0D : Γ ⊢[PRAAx] lt zero D := lt_of_lt_of_le (le_refl one) hD
  have hD_1 : Γ ⊢[PRAAx] one + pred D ≐ D :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred D ≐ succ (pred D)).eqTrans (Common.pos_of_one_le hD).eqSymm
  let rows := towerEImages q F R S W a D B
  have hsplit : Γ ⊢[PRAAx] towerEval q F R S X D rows ≐
      coeffAdd q F (towerEval q F R S X one rows)
        (coeffMul q F R S (coeffPower q F R S X one) (towerTail q F R S X one (pred D) rows)) :=
    (tower_eval_congr q F R S (.eqRefl X) hD_1.eqSymm (.eqRefl rows)).eqTrans
      (tower_eval_split q F R S X one (pred D) rows hq hF hR)
  have hhead : Γ ⊢[PRAAx] towerEval q F R S X one rows ≐ packedEval q F R S W a e := by
    have hp1 := tower_e_prefix_succ q F R S W X a D zero B h0D
    have h0 : Γ ⊢[PRAAx] towerEval q F R S X zero rows ≐ coeffZero q F :=
      tower_eval_zero q F R S X rows
    have hred_e := monic_eval_reduced q F R S W a e posq
    have hterm0 : Γ ⊢[PRAAx]
        coeffMul q F R S (coeffPower q F R S X zero) (packedEval q F R S W a (entry B zero)) ≐
        packedEval q F R S W a e :=
      (mul_pair_congr q F R S (coeff_power_zero q F R S X)
        (monic_eval_congr q F R S W a hb0)).eqTrans
        ((monic_unit_action q F R S (packedEval q F R S W a e) hq hF hR).eqTrans hred_e)
    exact hp1.eqTrans ((sum_congr q F h0 hterm0).eqTrans
      ((add_comm_vec q F (coeffZero q F) (packedEval q F R S W a e)).eqTrans
        (coeff_add_zero_of_red q F (packedEval q F R S W a e) posq hred_e)))
  have htail0 : Γ ⊢[PRAAx] towerTail q F R S X one (pred D) rows ≐ coeffZero q F := by
    dsimp only [rows]
    unfold towerTail
    refine fold_zero towerBody q F (pred D)
      (crossData q F R S X (towerEImages q F R S W a D B) one) ?_
    ipra_enter [hj] with [posq, hD_1, hbt]
      using [subst_crossData, subst_towerEImages, subst_coeffZero, subst_packedEvalData,
        subst_lt, subst_entry, subst_up_shift_raw]
    ipra_scope j sh Δ shifting [q, F, R, S, W, X, a, D, B]
    let rows' := towerEImages q' F' R' S' W' a' D' B'
    have h1j : Δ ⊢[PRAAx] one + j ≐ succ j := by ipra_ring
    have hsjD : Δ ⊢[PRAAx] lt (succ j) D' :=
      le_congr (by ipra_ring : Δ ⊢[PRAAx] one + succ j ≐ succ (succ j)) hD_1 (add_le_add_left one hj)
    have hrow0 : Δ ⊢[PRAAx] entry rows' (one + j) ≐ coeffZero q' F' :=
      (entry_congr (.eqRefl rows') h1j).eqTrans
        ((tower_e_images_at q' F' R' S' W' a' D' B' (succ j) hsjD).eqTrans
          ((monic_eval_congr q' F' R' S' W' a' (all_pos_entry_zero_at q' a' D' B' j hbt hsjD)).eqTrans
            ((monic_eval_at q' F' R' S' W' a' (coeffZero q' a')).eqSymm.eqTrans
              (monic_eval_additive q' F' R' S' W' a' posq).andE₁)))
    exact (tower_body_at q' F' R' S' X' rows' one j).eqTrans
      ((mul_pair_congr q' F' R' S' (.eqRefl _) hrow0).eqTrans
        (empty_product q' F' R' S' (coeffPower q' F' R' S' X' j)))
  have hmul0 : Γ ⊢[PRAAx]
      coeffMul q F R S (coeffPower q F R S X one) (towerTail q F R S X one (pred D) rows) ≐
      coeffZero q F :=
    (mul_pair_congr q F R S (.eqRefl _) htail0).eqTrans
      (empty_product q F R S (coeffPower q F R S X one))
  exact hsplit.eqTrans ((sum_congr q F hhead hmul0).eqTrans
    (coeff_add_zero_of_red q F (packedEval q F R S W a e) posq
      (monic_eval_reduced q F R S W a e posq)))

omit [PackedMonicCoefficients] in
/-- Full vector recovery in `𝒜'`: if a reduced vector `v` has `0`-th `towerEDigits`
entry equal to `clearedScalar p d a R0 S0 y` and all positive `towerEDigits` entries
equal to `coeffZero q a`, then `v ≐ clearedScalar p d F R S y` (and hence all
coordinates `l` match). -/
theorem tower_e_digits_eq_cleared_scalar
    (p d F N A D a R S R0 S0 S₂ U0 Y X W C v y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] polyMonic (pw p (d + d)) two (weightedRoot (pw p (d + d)) zero zero) S₂ N
      (scalarImage (pw p (d + d)) two N A) a)
    (hR_eq : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p (d + d)) F
      (substitutionVector (pw p (d + d)) F N A D (coeffScale (pw p (d + d)) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p (d + d)) F R S (basis (pw p (d + d)) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p (d + d)) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p (d + d)) F (basis (pw p (d + d)) F one)
      (coeffMul (pw p (d + d)) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p (d + d)) F R S X D ≐ coeffScale (pw p (d + d)) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p (d + d)) a R0 S0 (pw p (d + d)) F R S
      (packedEvalData (pw p (d + d)) F R S W a))
    (hR0 : Γ ⊢[PRAAx] lt R0 (pw (pw p (d + d)) a))
    (hred : Γ ⊢[PRAAx] coeffScale (pw p (d + d)) F one v ≐ v)
    (hd0 :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] entry (towerEDigits q F R S Y X C N A D a S₂ U0 p v (d + d)) zero ≐
        clearedScalar p d a R0 S0 y)
    (hdt :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶ lt zero (var 0) ⟶
        entry (Syn.shift (towerEDigits q F R S Y X C N A D a S₂ U0 p v (d + d))) (var 0) ≐
          coeffZero (Syn.shift q) (Syn.shift a))) :
    (Γ ⊢[PRAAx] v ≐ clearedScalar p d F R S y) ∧
    (∀ l : PTm n, Γ ⊢[PRAAx] entry v l ≐ entry (clearedScalar p d F R S y) l) := by
  let q := pw p (d + d)
  have posp := le_trans Common.one_le_two hp
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp (d + d)
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR' : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR_eq.eqSymm (.eqRefl _) hR₀
  have hX' : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A :=
    hX.eqTrans (packed_eval_point_congr q F R S (succ a) A hY.eqSymm)
  have hW' : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C) :=
    hW.eqTrans (sum_congr q F hY.eqSymm (.eqRefl _))
  have hexp := tower_e_expansion p (d + d) F R S N A D a S₂ U0 Y X W C v
    hq hF hR' hD hFD size hG hX' hY hW' root
  have hc := tower_e_eval_const0 q F R S W X a D (clearedScalar p d a R0 S0 y)
    (towerEDigits q F R S Y X C N A D a S₂ U0 p v (d + d))
    hq hF1 hR' hD hd0 hdt
  have hev := tower_cleared_scalar_from_E p d F R S a R0 S0 W y hq ha hR0 hF1 hR' hom
  have hfull : Γ ⊢[PRAAx] v ≐ clearedScalar p d F R S y :=
    hred.eqSymm.eqTrans (hexp.eqSymm.eqTrans (hc.eqTrans hev))
  exact ⟨hfull, fun l => entry_congr hfull (.eqRefl l)⟩

end NormalizedReadsAndRecovery

#print axioms tower_retract_body_at
#print axioms tower_coeff_retraction
#print axioms tower_hom_nat_scale
#print axioms tower_word_dilation_descent
#print axioms tower_retract_source_at
#print axioms tower_retract_word_rescale
#print axioms tower_normalized_read_source_lift
#print axioms tower_normalized_read_scaled_target
#print axioms tower_e_digits_eq_cleared_scalar

end LeanProofs.IPRA.Algebra.FiniteSeries
