import IPRADerivations.Algebra.FiniteSeries.TowerRamifiedBase
import IPRADerivations.Algebra.FiniteSeries.TowerMatrixBridge
import IPRADerivations.Algebra.FiniteSeries.PacketUnitLift

/-! # Residue-to-Base Hensel Lifting (`k → E`) and Tower Embeddings (`E → 𝒜'`)

Constructive Hensel lifting from the residue field `k = (ℤ/p)[ȳ]/(f₀)` to the
unramified base ring `E = (ℤ/q)[w]/(f₀)` (`q = p^k`) and embeddings into the
ramified tower packet `𝒜' = (ℤ/q)[Y]/(f₀(Y)^D - p U₀)` (with zero `GRH` imports):

1. **Section 1 (`k → E` Hensel Lifts in `TowerResidue` / `PacketUnitLift` / `HenselRootsAndUnits`)**:
   - `e_res_eval_eq_scale`, `e_residue_zero_multiple`: identifies the residue map
     `composeBody projectBody packedEvalBody : E → k` with `coeffScale p a one`
     and extracts `p • quotientVector p a d = d` on its kernel.
   - `tower_e_unit_lift`: lifts any inverse pair `(c, w)` modulo `p` to an exact
     unit inverse `(c, v_E)` in `E` preserving residues modulo `p`.
   - `tower_e_root_of_unity`, `tower_e_separated_at`, `tower_e_separated_powers`:
     lifts any `H`-th root of unity (`p ∤ H`) and its `separatedPowers` certificate
     from `k` to `E`.
   - `tower_e_square_root`, `tower_e_neg_scalar_sqrt`: for odd `p` (`2 · inv2 ≡ 1 mod p`),
     lifts square roots from `k` to `E`, including `α_E² = -(δ • 1)` with explicit inverse.
2. **Section 2 (`E → 𝒜'` Tower Embeddings & Ramified Quadratic Base from Residue Roots)**:
   - `tower_root_of_unity_embed`: embeds `Z_E` into `Z_𝒜 ∈ 𝒜'`, transferring
     `separatedPowers` via `MapSeparation` and proving residue compatibility in `𝒜̄`.
   - `tower_square_root_embed`: embeds `α_E` (`α_E² = -(δ • 1)`) into `𝒜'`.
   - `tower_ramified_quadratic_of_residue_sqrt`: constructs the ramified quadratic
     base (`Xtilde^D = p • (-C_emb²)`, `P² = -p`, `B_emb · Xtilde^I = -P`, `B_emb² = -(δ • 1)`)
     directly from a residue-field square root of `-δ` in `k`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (quotientVector subst_quotientVector)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open MonicCoefficients (monic_unit_action monic_eval_self)

section ResidueToBaseHensel

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
@[simp] private theorem subst_residueVector {m : ℕ} (σ : Fin n → PTm m) (p a A : PTm n) :
    Syn.subst σ (residueVector p a A) =
      residueVector (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ A) := by
  simp only [residueVector, subst_scalarVector, PTm.subst_pred]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem coeff_unit_rel_congr (q F R R' S : PTm n) (h : Γ ⊢[PRAAx] R ≐ R') :
    Γ ⊢[PRAAx] coeffUnit q F R S ≐ coeffUnit q F R' S := by
  ipra_rw [h] using [subst_coeffUnit]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem coeff_mul_rel_congr (q F R R' S A B : PTm n) (h : Γ ⊢[PRAAx] R ≐ R') :
    Γ ⊢[PRAAx] coeffMul q F R S A B ≐ coeffMul q F R' S A B := by
  ipra_rw [h] using [subst_coeffMul]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem coeff_power_rel_congr (q F R R' S X m : PTm n) (h : Γ ⊢[PRAAx] R ≐ R') :
    Γ ⊢[PRAAx] coeffPower q F R S X m ≐ coeffPower q F R' S X m := by
  ipra_rw [h] using [subst_coeffPower]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem coeff_mul_scale_one_left (q F R S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F one A) B ≐ coeffMul q F R S A B :=
  (coeff_scalar_left q F R S one A B hq).eqTrans (one_product q F R S A B hq)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem coeff_mul_scale_one_right (q F R S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffScale q F one B) ≐ coeffMul q F R S A B :=
  (coeff_scalar_right q F R S one A B hq hF).eqTrans (one_product q F R S A B hq)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem coeff_power_scale_one (q F R S Z m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffScale q F one Z) m ≐ coeffPower q F R S Z m := by
  ipra_induct m using [subst_coeffPower, subst_coeffScale]
  · exact (coeff_power_zero q F R S _).eqTrans (coeff_power_zero q F R S _).eqSymm
  · ipra_step [ih] with [hq, hF] using [subst_coeffPower, subst_coeffScale]
    refine (coeff_power_succ _ _ _ _ _ _).eqTrans ?_
    refine ((mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans
      (coeff_mul_scale_one_right _ _ _ _ _ _ hq hF)).eqTrans ?_
    exact (coeff_power_succ _ _ _ _ _ _).eqSymm

omit [ModularCoefficients] [MonicCoefficients] [PackedMonicCoefficients] in
private theorem scale_p_one_of_scale_q_one (p q a v : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q) :
    Γ ⊢[PRAAx] coeffScale p a one (coeffScale q a one v) ≐ coeffScale p a one v := by
  simp only [CoordinateCoefficients.coordinate_scale]
  refine packed_vectors_eq_of_entries a _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hi] with [hp, hq, hd] using [subst_scalarVector, dvd]
  ipra_scope i sh Δ shifting [p, q, a, v]
  have h1 := Common.pos_of_two_le hp
  have h2 := Common.pos_of_two_le hq
  exact (scalar_vector_at p' a' one (scalarVector q' a' one v') i hi).eqTrans
    ((congrAp2 remF ((one_mul _).eqTrans (scalar_vector_at q' a' one v' i hi)) (.eqRefl p')).eqTrans
      ((remdvd h1 h2 hd).eqTrans (scalar_vector_at p' a' one v' i hi).eqSymm))

omit [ModularCoefficients] [PackedMonicCoefficients] in
/-- The residue map `composeBody projectBody packedEvalBody : E → k` acts as
coordinatewise reduction `coeffScale p a one`. -/
theorem e_res_eval_eq_scale (p N A a T0 v : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] le two a) :
    let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
    let x1 := pairT (pairT p a) (packedEvalData p a r1 T0 (basis p a one) a)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) v x1 ≐ coeffScale p a one v := by
  intro r1 x1
  have posp := le_trans Common.one_le_two hp
  have hr1 : Γ ⊢[PRAAx] lt r1 (pw p a) := generator_relation_lt p a _ posp
  refine (compose_body projectBody packedEvalBody v (pairT p a)
    (packedEvalData p a r1 T0 (basis p a one) a)).eqTrans ?_
  have hproj : Γ ⊢[PRAAx] inst2 projectBody v (pairT p a) ≐ coeffScale p a one v := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact project_body p a v
  refine (congrInst2 packedEvalBody hproj (.eqRefl _)).eqTrans ?_
  refine (monic_eval_at p a r1 T0 (basis p a one) a (coeffScale p a one v)).eqTrans ?_
  refine (monic_eval_self p a r1 T0 (coeffScale p a one v) hp ha hr1).eqTrans ?_
  exact coeff_scale_one_scale p a one v posp

omit [ModularCoefficients] [PackedMonicCoefficients] in
/-- Any reduced vector in `E` annihilated by `composeBody projectBody packedEvalBody : E → k`
is `p` times its coordinatewise quotient `quotientVector p a d`. -/
theorem e_residue_zero_multiple (p q N A a T0 d : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (ha : Γ ⊢[PRAAx] le two a) (hred : Γ ⊢[PRAAx] coeffScale q a one d ≐ d)
    (hz :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x1 := pairT (pairT p a) (packedEvalData p a r1 T0 (basis p a one) a)
      Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) d x1 ≐ coeffZero p a) :
    Γ ⊢[PRAAx] coeffScale q a p (quotientVector p a d) ≐ d := by
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  have hz' : Γ ⊢[PRAAx] coeffScale p a one d ≐ coeffZero p a :=
    (e_res_eval_eq_scale p N A a T0 d hp ha).eqSymm.eqTrans hz
  exact vector_multiple_of_residue_zero p q a d posp posq hd hred hz'

/-- Lift any inverse pair `(c, w)` modulo `p` in `k = (ℤ/p)[ȳ]/(f₀)` to a reduced
inverse `v_E` of `c` in `E = (ℤ/q)[w]/(f₀)` (`q = p^k`) with `v_E ≡ w (mod p)`. -/
theorem tower_e_unit_lift (p k N A a S0 T0 c w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le a N)
    (resid :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] coeffMul p a r1 T0 (coeffScale p a one c) (coeffScale p a one w) ≐
        coeffUnit p a r1 T0) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let d := coeffSub q a (coeffUnit q a R0 S0) (coeffMul q a R0 S0 c w)
    let v_E := coeffMul q a R0 S0 w (geometric q a R0 S0 (coeffScale q a p (quotientVector p a d)) k)
    Γ ⊢[PRAAx] coeffScale q a one v_E ≐ v_E ⋏
      coeffMul q a R0 S0 c v_E ≐ coeffUnit q a R0 S0 ⋏
      coeffScale p a one v_E ≐ coeffScale p a one w := by
  intro q R0 d v_E
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hpk : Γ ⊢[PRAAx] dvd q (pw p k) := dvd_self' (Common.pos_of_one_le (pw_one_le posp k))
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have ha1 := le_trans Common.one_le_two ha
  have hR0 : Γ ⊢[PRAAx] lt R0 (pw q a) := generator_relation_lt q a _ posq
  have hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := pred_rem_of_dvd p q posp posq hd
  let r1_sub := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  let x1 := pairT (pairT p a) (packedEvalData p a r1_sub T0 (basis p a one) a)
  let φ := composeBody projectBody packedEvalBody
  have hr1_sub : Γ ⊢[PRAAx] lt r1_sub (pw p a) := generator_relation_lt p a _ posp
  have hr_eq := generatorRelation_one_eq_residue p a N A hp ha haN
  have resid_sub : Γ ⊢[PRAAx] coeffMul p a r1_sub T0 (coeffScale p a one c) (coeffScale p a one w) ≐
      coeffUnit p a r1_sub T0 :=
    (coeff_mul_rel_congr p a r1_sub _ T0 _ _ hr_eq).eqTrans
      (resid.eqTrans (coeff_unit_rel_congr p a _ r1_sub T0 hr_eq.eqSymm))
  have hom : Γ ⊢[PRAAx] coeffHom φ q a R0 S0 p a r1_sub T0 x1 :=
    tower_base_residue_hom p q a N A S0 T0 hp hq hd ha haN
  have hc_res := e_res_eval_eq_scale p N A a T0 c hp ha
  have hw_res := e_res_eval_eq_scale p N A a T0 w hp ha
  have hsame : Γ ⊢[PRAAx] inst2 φ (coeffUnit q a R0 S0) x1 ≐
      inst2 φ (coeffMul q a R0 S0 c w) x1 :=
    hom.andE₂.andE₁.eqTrans
      (resid_sub.eqSymm.eqTrans
        ((mul_pair_congr p a r1_sub T0 hc_res.eqSymm hw_res.eqSymm).eqTrans
          (coeff_map_mul φ q a R0 S0 p a r1_sub T0 x1 c w hom).eqSymm))
  have hz : Γ ⊢[PRAAx] inst2 φ d x1 ≐ coeffZero p a :=
    coeff_map_difference φ p q a R0 S0 a r1_sub T0 x1 (coeffUnit q a R0 S0) (coeffMul q a R0 S0 c w)
      hp hq hpred ha1 hR0 ha1 hr1_sub hom hsame
  have hd_red : Γ ⊢[PRAAx] coeffScale q a one d ≐ d := coeff_add_reduced_any q a _ _ posq
  have hmult : Γ ⊢[PRAAx] coeffScale q a p (quotientVector p a d) ≐ d :=
    e_residue_zero_multiple p q N A a T0 d hp hq hd ha hd_red hz
  have hdef := defect_of_difference q a R0 S0 c w (coeffScale q a p (quotientVector p a d))
    posq (unit_reduced q a R0 S0 hq ha1 hR0) (coeff_scale_one_scale q a p _ posq) hmult.eqSymm
  have hinv : Γ ⊢[PRAAx] coeffMul q a R0 S0 c v_E ≐ coeffUnit q a R0 S0 :=
    unit_lift_scaled q a R0 S0 c w p (quotientVector p a d) k hq ha1 hR0 hpk hdef
  have hv_red : Γ ⊢[PRAAx] coeffScale q a one v_E ≐ v_E := one_product q a R0 S0 _ _ posq
  have hcv_k : Γ ⊢[PRAAx] coeffMul p a r1_sub T0 (coeffScale p a one c) (coeffScale p a one v_E) ≐
      coeffUnit p a r1_sub T0 :=
    (mul_pair_congr p a r1_sub T0 hc_res.eqSymm (e_res_eval_eq_scale p N A a T0 v_E hp ha).eqSymm).eqTrans
      ((coeff_map_mul φ q a R0 S0 p a r1_sub T0 x1 c v_E hom).eqSymm.eqTrans
        ((congrInst2 φ hinv (.eqRefl x1)).eqTrans hom.andE₂.andE₁))
  have hwc_k : Γ ⊢[PRAAx] coeffMul p a r1_sub T0 (coeffScale p a one w) (coeffScale p a one c) ≐
      coeffUnit p a r1_sub T0 :=
    (coeff_mul_comm p a r1_sub T0 _ _ posp ha1).eqTrans resid_sub
  have hw_red_k : Γ ⊢[PRAAx] coeffScale p a one (coeffScale p a one w) ≐ coeffScale p a one w :=
    coeff_scale_one_scale p a one w posp
  have hv_red_k : Γ ⊢[PRAAx] coeffScale p a one (coeffScale p a one v_E) ≐ coeffScale p a one v_E :=
    coeff_scale_one_scale p a one v_E posp
  have hmod : Γ ⊢[PRAAx] coeffScale p a one v_E ≐ coeffScale p a one w :=
    (coeff_unit_mul_of_red p a r1_sub T0 (coeffScale p a one v_E) hp ha1 hr1_sub hv_red_k).eqSymm.eqTrans
      ((mul_pair_congr p a r1_sub T0 hwc_k.eqSymm (.eqRefl _)).eqTrans
        ((coeff_mul_assoc p a r1_sub T0 _ _ _ hp ha1 hr1_sub).eqTrans
          ((mul_pair_congr p a r1_sub T0 (.eqRefl _) hcv_k).eqTrans
            (coeff_mul_unit_of_red p a r1_sub T0 (coeffScale p a one w) hp ha1 hr1_sub hw_red_k))))
  exact .andI hv_red (.andI hinv hmod)

/-- Hensel lift of an `H`-th root of unity (`p ∤ H`, certified by `rem (H * H_inv) p = 1`)
from the residue field `k = (ℤ/p)[ȳ]/(f₀)` to `E = (ℤ/q)[w]/(f₀)` (`q = p^k`). -/
theorem tower_e_root_of_unity (p k N A a S0 T0 H H_inv Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le a N)
    (hH : Γ ⊢[PRAAx] le one H) (hHinv : Γ ⊢[PRAAx] rem (H * H_inv) p ≐ one)
    (hZ :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] coeffPower p a r1 T0 Z_k H ≐ coeffUnit p a r1 T0) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let w0 := coeffScale q a one Z_k
    let Z_E := nthRootIter q a R0 S0 (coeffUnit q a R0 S0) H w0 (coeffScale q a H_inv w0) k
    Γ ⊢[PRAAx] coeffScale q a one Z_E ≐ Z_E ⋏
      coeffPower q a R0 S0 Z_E H ≐ coeffUnit q a R0 S0 ⋏
      coeffMul q a R0 S0 Z_E (coeffPower q a R0 S0 Z_E (pred H)) ≐ coeffUnit q a R0 S0 ⋏
      coeffScale p a one Z_E ≐ coeffScale p a one Z_k := by
  intro q R0 w0 Z_E
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have ha1 := le_trans Common.one_le_two ha
  have hR0 : Γ ⊢[PRAAx] lt R0 (pw q a) := generator_relation_lt q a _ posq
  have hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := pred_rem_of_dvd p q posp posq hd
  let unitE := coeffUnit q a R0 S0
  let r1_sub := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  let x1 := pairT (pairT p a) (packedEvalData p a r1_sub T0 (basis p a one) a)
  let φ := composeBody projectBody packedEvalBody
  have hr1_sub : Γ ⊢[PRAAx] lt r1_sub (pw p a) := generator_relation_lt p a _ posp
  have hr_eq := generatorRelation_one_eq_residue p a N A hp ha haN
  have hZ_sub : Γ ⊢[PRAAx] coeffPower p a r1_sub T0 Z_k H ≐ coeffUnit p a r1_sub T0 :=
    (coeff_power_rel_congr p a r1_sub _ T0 Z_k H hr_eq).eqTrans
      (hZ.eqTrans (coeff_unit_rel_congr p a _ r1_sub T0 hr_eq.eqSymm))
  have hom : Γ ⊢[PRAAx] coeffHom φ q a R0 S0 p a r1_sub T0 x1 :=
    tower_base_residue_hom p q a N A S0 T0 hp hq hd ha haN
  have hw0_k : Γ ⊢[PRAAx] inst2 φ w0 x1 ≐ coeffScale p a one Z_k :=
    (e_res_eval_eq_scale p N A a T0 w0 hp ha).eqTrans
      (scale_p_one_of_scale_q_one p q a Z_k hp hq hd)
  let P0 := coeffPower q a R0 S0 w0 H
  let d := coeffSub q a P0 unitE
  let a0 := quotientVector p a d
  have hP0_red : Γ ⊢[PRAAx] coeffScale q a one P0 ≐ P0 :=
    one_fixes_power q a R0 S0 w0 H hq ha1 hR0
  have hP0_k : Γ ⊢[PRAAx] inst2 φ P0 x1 ≐ coeffUnit p a r1_sub T0 :=
    (coeff_map_power φ q a R0 S0 p a r1_sub T0 x1 w0 H hom).eqTrans
      ((coeff_power_congr p a r1_sub T0 hw0_k (.eqRefl H)).eqTrans
        ((coeff_power_scale_one p a r1_sub T0 Z_k H posp ha1).eqTrans hZ_sub))
  have hz_d : Γ ⊢[PRAAx] inst2 φ d x1 ≐ coeffZero p a :=
    coeff_map_difference φ p q a R0 S0 a r1_sub T0 x1 P0 unitE
      hp hq hpred ha1 hR0 ha1 hr1_sub hom (hP0_k.eqTrans hom.andE₂.andE₁.eqSymm)
  have hd_red : Γ ⊢[PRAAx] coeffScale q a one d ≐ d := coeff_add_reduced_any q a _ _ posq
  have ha0_eq : Γ ⊢[PRAAx] coeffScale q a p a0 ≐ d :=
    e_residue_zero_multiple p q N A a T0 d hp hq hd ha hd_red hz_d
  have hw0_pow : Γ ⊢[PRAAx] P0 ≐ coeffAdd q a unitE (coeffScale q a p a0) := by
    have h1 := coeff_add_of_sub q a d unitE P0 posq
      (unit_reduced q a R0 S0 hq ha1 hR0) hP0_red (.eqRefl d)
    exact h1.eqSymm.eqTrans ((add_comm_vec q a d unitE).eqTrans (sum_congr q a (.eqRefl unitE) ha0_eq.eqSymm))
  have hLift := padic_root_of_unity p k a R0 S0 H H_inv w0 a0
    hp hk ha1 hR0 hH hHinv (coeff_scale_one_scale q a one Z_k posq) hw0_pow
  have hZ_red := hLift.andE₁
  have hZ_H := hLift.andE₂.andE₁
  have hZ_inv := hLift.andE₂.andE₂.andE₁
  have hZ_mod := hLift.andE₂.andE₂.andE₂
  let WitC := nthRootWitC q a R0 S0 unitE H (coeffScale q a p unitE) w0
    (coeffScale q a H_inv w0) (coeffScale q a one a0)
    (coeffSub q a (coeffNeg q a (coeffScale q a (quo (H * H_inv) p) unitE))
      (coeffScale q a (H * H_inv) (coeffScale q a one a0))) k
  have hWit0 : Γ ⊢[PRAAx] inst2 φ (coeffScale q a p WitC) x1 ≐ coeffZero p a :=
    (coeff_map_scale_of_hom φ q a R0 S0 p a r1_sub T0 x1 p WitC hq ha1 hR0 hp ha1 hr1_sub hom).eqTrans
      (ModularCoefficients.coeff_scale_dvd p a p _ posp (dvd_self' (Common.pos_of_one_le posp)))
  have hZ_k_eq : Γ ⊢[PRAAx] coeffScale p a one Z_E ≐ coeffScale p a one Z_k :=
    (e_res_eval_eq_scale p N A a T0 Z_E hp ha).eqSymm.eqTrans
      ((congrInst2 φ hZ_mod (.eqRefl x1)).eqTrans
        ((coeff_map_add φ q a R0 S0 p a r1_sub T0 x1 w0 _ hom).eqTrans
          ((sum_congr p a hw0_k hWit0).eqTrans
            (coeff_add_zero_of_red p a _ posp (coeff_scale_one_scale p a one Z_k posp)))))
  exact .andI hZ_red (.andI hZ_H (.andI hZ_inv hZ_k_eq))

private theorem tower_e_separated_at_body (p k N A a S0 T0 Z_k Z_E j d0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le a N)
    (hZ_k_eq : Γ ⊢[PRAAx] coeffScale p a one Z_E ≐ coeffScale p a one Z_k)
    (hd0 :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] d0 ≐ coeffAdd p a (coeffUnit p a r1 T0)
        (coeffMul p a r1 T0 (coeffPower p a r1 T0 Z_k j) d0)) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    Γ ⊢[PRAAx] separatedFromOne q a R0 S0 (coeffPower q a R0 S0 Z_E j) := by
  intro q R0
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have ha1 := le_trans Common.one_le_two ha
  have hR0 : Γ ⊢[PRAAx] lt R0 (pw q a) := generator_relation_lt q a _ posq
  let r1 := generatorRelation p a (residueVector p a A)
  let r1_sub := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  let x1 := pairT (pairT p a) (packedEvalData p a r1_sub T0 (basis p a one) a)
  let φ := composeBody projectBody packedEvalBody
  have hr1_sub : Γ ⊢[PRAAx] lt r1_sub (pw p a) := generator_relation_lt p a _ posp
  have hr_eq := generatorRelation_one_eq_residue p a N A hp ha haN
  have hom : Γ ⊢[PRAAx] coeffHom φ q a R0 S0 p a r1_sub T0 x1 :=
    tower_base_residue_hom p q a N A S0 T0 hp hq hd ha haN
  let unitK := coeffUnit p a r1_sub T0
  let zjK := coeffPower p a r1_sub T0 Z_k j
  let zjE := coeffPower q a R0 S0 Z_E j
  let c := coeffSub q a (coeffUnit q a R0 S0) zjE
  have h_mul : Γ ⊢[PRAAx] coeffMul p a r1 T0 (coeffPower p a r1 T0 Z_k j) d0 ≐
      coeffMul p a r1_sub T0 zjK d0 :=
    (coeff_mul_rel_congr p a r1 r1_sub T0 _ d0 hr_eq.eqSymm).eqTrans
      (mul_pair_congr p a r1_sub T0
        (coeff_power_rel_congr p a r1 r1_sub T0 Z_k j hr_eq.eqSymm) (.eqRefl d0))
  have hd0_sub : Γ ⊢[PRAAx] d0 ≐ coeffAdd p a unitK (coeffMul p a r1_sub T0 zjK d0) :=
    hd0.eqTrans (sum_congr p a (coeff_unit_rel_congr p a r1 r1_sub T0 hr_eq.eqSymm) h_mul)
  have hd0_red : Γ ⊢[PRAAx] coeffScale p a one d0 ≐ d0 :=
    (scalar_right_congr p a one hd0_sub).eqTrans
      ((coeff_add_reduced_any p a _ _ posp).eqTrans hd0_sub.eqSymm)
  have he_eval (v : PTm n) : Γ ⊢[PRAAx] inst2 φ v x1 ≐ coeffScale p a one v :=
    e_res_eval_eq_scale p N A a T0 v hp ha
  have hz_img : Γ ⊢[PRAAx] inst2 φ zjE x1 ≐ zjK :=
    (coeff_map_power φ q a R0 S0 p a r1_sub T0 x1 Z_E j hom).eqTrans
      ((coeff_power_congr p a r1_sub T0 ((he_eval Z_E).eqTrans hZ_k_eq) (.eqRefl j)).eqTrans
        (coeff_power_scale_one p a r1_sub T0 Z_k j posp ha1))
  have hc_img : Γ ⊢[PRAAx] inst2 φ c x1 ≐ coeffSub p a unitK zjK :=
    (coeff_map_sub φ q a R0 S0 p a r1_sub T0 x1 (coeffUnit q a R0 S0) zjE
      hq ha1 hR0 hp ha1 hr1_sub hom).eqTrans
      (coeffSub_congr p a hom.andE₂.andE₁ hz_img)
  have hunit_mul_d0 : Γ ⊢[PRAAx] coeffMul p a r1_sub T0 (coeffSub p a unitK zjK) d0 ≐ unitK := by
    have hm1 := coeff_mul_sub_left p a r1_sub T0 unitK zjK d0 posp
    have hm2 := coeffSub_congr p a (coeff_unit_mul_of_red p a r1_sub T0 d0 hp ha1 hr1_sub hd0_red)
      (.eqRefl (coeffMul p a r1_sub T0 zjK d0))
    have hm3 := (coeffSub_congr p a hd0_sub (.eqRefl _)).eqTrans
      ((add_assoc_vec p a unitK (coeffMul p a r1_sub T0 zjK d0)
          (coeffNeg p a (coeffMul p a r1_sub T0 zjK d0)) posp).eqTrans
        ((sum_congr p a (.eqRefl unitK)
            (coeff_add_neg_of_red p a (coeffMul p a r1_sub T0 zjK d0) posp
              (one_product p a r1_sub T0 zjK d0 posp))).eqTrans
          (coeff_add_zero_of_red p a unitK posp (coeff_unit_one p a r1_sub T0 hp ha1 hr1_sub))))
    exact hm1.eqTrans (hm2.eqTrans hm3)
  have hresid_r1 : Γ ⊢[PRAAx] coeffMul p a r1 T0 (coeffScale p a one c) (coeffScale p a one d0) ≐
      coeffUnit p a r1 T0 :=
    (coeff_mul_rel_congr p a r1 r1_sub T0 _ _ hr_eq.eqSymm).eqTrans
      (((mul_pair_congr p a r1_sub T0 ((he_eval c).eqSymm.eqTrans hc_img) hd0_red).eqTrans
        hunit_mul_d0).eqTrans (coeff_unit_rel_congr p a r1_sub r1 T0 hr_eq))
  have hLift := tower_e_unit_lift p k N A a S0 T0 c d0 hp hk ha haN hresid_r1
  let d_lift := coeffSub q a (coeffUnit q a R0 S0) (coeffMul q a R0 S0 c d0)
  let D_wit := coeffMul q a R0 S0 d0
    (geometric q a R0 S0 (coeffScale q a p (quotientVector p a d_lift)) k)
  have hD_red : Γ ⊢[PRAAx] coeffScale q a one D_wit ≐ D_wit :=
    one_product q a R0 S0 d0 _ posq
  have hcMul_eq : Γ ⊢[PRAAx] coeffSub q a (coeffMul q a R0 S0 (coeffUnit q a R0 S0) D_wit)
      (coeffMul q a R0 S0 zjE D_wit) ≐ coeffUnit q a R0 S0 :=
    (coeff_mul_sub_left q a R0 S0 (coeffUnit q a R0 S0) zjE D_wit posq).eqSymm.eqTrans
      hLift.andE₂.andE₁
  have hD_sub_M : Γ ⊢[PRAAx] coeffAdd q a D_wit (coeffNeg q a (coeffMul q a R0 S0 zjE D_wit)) ≐
      coeffUnit q a R0 S0 :=
    (coeffSub_congr q a (coeff_unit_mul_of_red q a R0 S0 D_wit hq ha1 hR0 hD_red).eqSymm
      (.eqRefl _)).eqTrans hcMul_eq
  let M := coeffMul q a R0 S0 zjE D_wit
  have hM_red : Γ ⊢[PRAAx] coeffScale q a one M ≐ M := one_product q a R0 S0 zjE D_wit posq
  have hD_eq := coeff_sub_of_add q a D_wit (coeffNeg q a M) (coeffUnit q a R0 S0)
    posq hD_red (coeff_neg_red q a M posq) hD_sub_M
  have hD_sep : Γ ⊢[PRAAx] D_wit ≐ coeffAdd q a (coeffUnit q a R0 S0) M :=
    hD_eq.eqTrans (sum_congr q a (.eqRefl _) (coeff_neg_neg_of_red q a M posq hM_red))
  exact separated_from_inverse q a R0 S0 zjE D_wit hD_sep

/-- Pointwise separation lift from `k` to `E` at a single exponent `j`. -/
theorem tower_e_separated_at (p k N A a S0 T0 Z_k Z_E j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le a N)
    (hZ_k_eq : Γ ⊢[PRAAx] coeffScale p a one Z_E ≐ coeffScale p a one Z_k)
    (hsep :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedFromOne p a r1 T0 (coeffPower p a r1 T0 Z_k j)) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    Γ ⊢[PRAAx] separatedFromOne q a R0 S0 (coeffPower q a R0 S0 Z_E j) := by
  intro q R0
  unfold separatedFromOne at hsep
  ipra_obtain hd0 := hsep with [hp, hk, ha, haN, hZ_k_eq]
    using [subst_coeffAdd, subst_coeffUnit, subst_coeffMul, subst_coeffPower,
      subst_generatorRelation, subst_residueVector, subst_coeffScale, pw]
  simpa only [q, R0, Syn.shift, subst_generatorRelation, subst_residueVector, pw, subst_ap2] using
    tower_e_separated_at_body (Syn.shift p) (Syn.shift k) (Syn.shift N) (Syn.shift A)
      (Syn.shift a) (Syn.shift S0) (Syn.shift T0) (Syn.shift Z_k) (Syn.shift Z_E)
      (Syn.shift j) (var 0) hp hk ha haN hZ_k_eq hd0

/-- Lift a `separatedPowers` certificate (`Z_k^H = 1` with `1 - Z_k^j` invertible
for all `0 < j < H`) from `k = (ℤ/p)[ȳ]/(f₀)` to `E = (ℤ/q)[w]/(f₀)` (`q = p^k`). -/
theorem tower_e_separated_powers (p k N A a S0 T0 H H_inv Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le a N)
    (hH : Γ ⊢[PRAAx] le one H) (hHinv : Γ ⊢[PRAAx] rem (H * H_inv) p ≐ one)
    (sep_k :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 T0 Z_k H) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let w0 := coeffScale q a one Z_k
    let Z_E := nthRootIter q a R0 S0 (coeffUnit q a R0 S0) H w0 (coeffScale q a H_inv w0) k
    Γ ⊢[PRAAx] separatedPowers q a R0 S0 Z_E H := by
  intro q R0 w0 Z_E
  have hroot := tower_e_root_of_unity p k N A a S0 T0 H H_inv Z_k hp hk ha haN hH hHinv sep_k.andE₁
  have hZ_k_eq : Γ ⊢[PRAAx] coeffScale p a one Z_E ≐ coeffScale p a one Z_k :=
    hroot.andE₂.andE₂.andE₂
  have off_k := sep_k.andE₂
  refine .andI hroot.andE₂.andE₁ ?_
  ipra_enter [hj, hnz] with [hp, hk, ha, haN, hZ_k_eq]
    using [subst_separatedFromOne, subst_coeffPower, subst_coeffUnit, subst_nthRootIter,
      subst_generatorRelation, subst_residueVector, subst_coeffScale, pw, subst_ap2]
  simpa only [q, R0, Syn.shift, subst_generatorRelation, subst_residueVector, pw, subst_ap2] using
    tower_e_separated_at (Syn.shift p) (Syn.shift k) (Syn.shift N) (Syn.shift A)
      (Syn.shift a) (Syn.shift S0) (Syn.shift T0) (Syn.shift Z_k) (Syn.shift Z_E) (var 0)
      hp hk ha haN hZ_k_eq (by
        simpa only [Syn.shift, subst_generatorRelation, subst_residueVector] using
          ((off_k.allOpen.wk2.impE hj).impE hnz))

/-- Hensel lift of a square root (`w0² = C_E`, `w0 · t0 = 1` in `k`) from the residue
field `k = (ℤ/p)[ȳ]/(f₀)` to `E = (ℤ/q)[w]/(f₀)` for odd `p` (`rem (2 · inv2) p = 1`). -/
theorem tower_e_square_root (p k N A a S0 T0 C_E inv2 w0 t0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le a N)
    (hC : Γ ⊢[PRAAx] coeffScale (pw p k) a one C_E ≐ C_E)
    (h2inv : Γ ⊢[PRAAx] rem (two * inv2) p ≐ one)
    (hw0_sq :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] coeffMul p a r1 T0 w0 w0 ≐ coeffScale p a one C_E)
    (ht0 :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] coeffMul p a r1 T0 w0 t0 ≐ coeffUnit p a r1 T0) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let unitE := coeffUnit q a R0 S0
    let w0_E := coeffScale q a one w0
    let t0_E := coeffScale q a one t0
    let u0 := coeffScale q a inv2 t0_E
    let α_E := nthRootIter q a R0 S0 C_E two w0_E u0 k
    let U_E := nthRootInvIter q a R0 S0 C_E two w0_E u0 k
    Γ ⊢[PRAAx] coeffScale q a one α_E ≐ α_E ⋏
      coeffScale q a one U_E ≐ U_E ⋏
      coeffMul q a R0 S0 α_E α_E ≐ C_E ⋏
      coeffMul q a R0 S0 (coeffScale q a two α_E) U_E ≐ unitE ⋏
      coeffScale p a one α_E ≐ coeffScale p a one w0 := by
  intro q R0 unitE w0_E t0_E u0 α_E U_E
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have ha1 := le_trans Common.one_le_two ha
  have hR0 : Γ ⊢[PRAAx] lt R0 (pw q a) := generator_relation_lt q a _ posq
  have hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := pred_rem_of_dvd p q posp posq hd
  let r1_sub := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  let x1 := pairT (pairT p a) (packedEvalData p a r1_sub T0 (basis p a one) a)
  let φ := composeBody projectBody packedEvalBody
  have hr1_sub : Γ ⊢[PRAAx] lt r1_sub (pw p a) := generator_relation_lt p a _ posp
  have hr_eq := generatorRelation_one_eq_residue p a N A hp ha haN
  have hw0_sq_sub : Γ ⊢[PRAAx] coeffMul p a r1_sub T0 w0 w0 ≐ coeffScale p a one C_E :=
    (coeff_mul_rel_congr p a r1_sub _ T0 w0 w0 hr_eq).eqTrans hw0_sq
  have ht0_sub : Γ ⊢[PRAAx] coeffMul p a r1_sub T0 w0 t0 ≐ coeffUnit p a r1_sub T0 :=
    (coeff_mul_rel_congr p a r1_sub _ T0 w0 t0 hr_eq).eqTrans
      (ht0.eqTrans (coeff_unit_rel_congr p a _ r1_sub T0 hr_eq.eqSymm))
  have hom : Γ ⊢[PRAAx] coeffHom φ q a R0 S0 p a r1_sub T0 x1 :=
    tower_base_residue_hom p q a N A S0 T0 hp hq hd ha haN
  have hw0_k : Γ ⊢[PRAAx] inst2 φ w0_E x1 ≐ coeffScale p a one w0 :=
    (e_res_eval_eq_scale p N A a T0 w0_E hp ha).eqTrans
      (scale_p_one_of_scale_q_one p q a w0 hp hq hd)
  have ht0_k : Γ ⊢[PRAAx] inst2 φ t0_E x1 ≐ coeffScale p a one t0 :=
    (e_res_eval_eq_scale p N A a T0 t0_E hp ha).eqTrans
      (scale_p_one_of_scale_q_one p q a t0 hp hq hd)
  let a0 := quotientVector p a (coeffSub q a (coeffMul q a R0 S0 w0_E w0_E) C_E)
  let b0 := quotientVector p a (coeffSub q a unitE (coeffMul q a R0 S0 w0_E t0_E))
  let inv := coeffAdd q a (coeffNeg q a (coeffScale q a (quo (two * inv2) p) unitE))
    (coeffScale q a (two * inv2) (coeffScale q a one b0))
  let d_sq := coeffSub q a (coeffMul q a R0 S0 w0_E w0_E) C_E
  have hsq_k : Γ ⊢[PRAAx] inst2 φ (coeffMul q a R0 S0 w0_E w0_E) x1 ≐ inst2 φ C_E x1 :=
    (coeff_map_mul φ q a R0 S0 p a r1_sub T0 x1 w0_E w0_E hom).eqTrans
      ((mul_pair_congr p a r1_sub T0 hw0_k hw0_k).eqTrans
        ((coeff_mul_scale_one_left p a r1_sub T0 w0 _ posp).eqTrans
          ((coeff_mul_scale_one_right p a r1_sub T0 w0 w0 posp ha1).eqTrans
            (hw0_sq_sub.eqTrans (e_res_eval_eq_scale p N A a T0 C_E hp ha).eqSymm))))
  have hz_sq : Γ ⊢[PRAAx] inst2 φ d_sq x1 ≐ coeffZero p a :=
    coeff_map_difference φ p q a R0 S0 a r1_sub T0 x1 (coeffMul q a R0 S0 w0_E w0_E) C_E
      hp hq hpred ha1 hR0 ha1 hr1_sub hom hsq_k
  have ha0 : Γ ⊢[PRAAx] coeffScale q a p a0 ≐ d_sq :=
    e_residue_zero_multiple p q N A a T0 d_sq hp hq hd ha (coeff_add_reduced_any q a _ _ posq) hz_sq
  let d_inv := coeffSub q a unitE (coeffMul q a R0 S0 w0_E t0_E)
  have hinv_k : Γ ⊢[PRAAx] inst2 φ unitE x1 ≐ inst2 φ (coeffMul q a R0 S0 w0_E t0_E) x1 :=
    hom.andE₂.andE₁.eqTrans
      (ht0_sub.eqSymm.eqTrans
        ((coeff_mul_scale_one_left p a r1_sub T0 w0 t0 posp).eqSymm.eqTrans
          ((coeff_mul_scale_one_right p a r1_sub T0 _ t0 posp ha1).eqSymm.eqTrans
            ((mul_pair_congr p a r1_sub T0 hw0_k.eqSymm ht0_k.eqSymm).eqTrans
              (coeff_map_mul φ q a R0 S0 p a r1_sub T0 x1 w0_E t0_E hom).eqSymm))))
  have hz_inv : Γ ⊢[PRAAx] inst2 φ d_inv x1 ≐ coeffZero p a :=
    coeff_map_difference φ p q a R0 S0 a r1_sub T0 x1 unitE (coeffMul q a R0 S0 w0_E t0_E)
      hp hq hpred ha1 hR0 ha1 hr1_sub hom hinv_k
  have hb0 : Γ ⊢[PRAAx] coeffScale q a p b0 ≐ d_inv :=
    e_residue_zero_multiple p q N A a T0 d_inv hp hq hd ha (coeff_add_reduced_any q a _ _ posq) hz_inv
  have hLift := padic_square_root p k a R0 S0 C_E inv2 w0_E t0_E a0 b0
    hp hk ha1 hR0 hC h2inv (coeff_scale_one_scale q a one w0 posq) ha0.eqSymm hb0.eqSymm
  let WitC := nthRootWitC q a R0 S0 C_E two (coeffScale q a p unitE) w0_E u0
    (coeffScale q a one a0) inv k
  have hWit0 : Γ ⊢[PRAAx] inst2 φ (coeffScale q a p WitC) x1 ≐ coeffZero p a :=
    (coeff_map_scale_of_hom φ q a R0 S0 p a r1_sub T0 x1 p WitC hq ha1 hR0 hp ha1 hr1_sub hom).eqTrans
      (ModularCoefficients.coeff_scale_dvd p a p _ posp (dvd_self' (Common.pos_of_one_le posp)))
  have hα_k : Γ ⊢[PRAAx] coeffScale p a one α_E ≐ coeffScale p a one w0 :=
    (e_res_eval_eq_scale p N A a T0 α_E hp ha).eqSymm.eqTrans
      ((congrInst2 φ hLift.andE₂.andE₂.andE₂.andE₂ (.eqRefl x1)).eqTrans
        ((coeff_map_add φ q a R0 S0 p a r1_sub T0 x1 w0_E _ hom).eqTrans
          ((sum_congr p a hw0_k hWit0).eqTrans
            (coeff_add_zero_of_red p a _ posp (coeff_scale_one_scale p a one w0 posp)))))
  exact .andI hLift.andE₁ (.andI hLift.andE₂.andE₁ (.andI hLift.andE₂.andE₂.andE₁
    (.andI hLift.andE₂.andE₂.andE₂.andE₁ hα_k)))

/-- Specialization of `tower_e_square_root` to `C_E := -(δ • 1)` in `E`,
giving `α_E² = -(δ • 1)` and `α_E · (2 • U_E) = 1` in `E`. -/
theorem tower_e_neg_scalar_sqrt (p k N A a S0 T0 δ inv2 w0 t0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le a N)
    (h2inv : Γ ⊢[PRAAx] rem (two * inv2) p ≐ one)
    (hw0_sq :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] coeffMul p a r1 T0 w0 w0 ≐ coeffNeg p a (coeffScale p a δ (basis p a zero)))
    (ht0 :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] coeffMul p a r1 T0 w0 t0 ≐ coeffUnit p a r1 T0) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let unitE := coeffUnit q a R0 S0
    let C_E := coeffNeg q a (coeffScale q a δ (basis q a zero))
    let w0_E := coeffScale q a one w0
    let t0_E := coeffScale q a one t0
    let u0 := coeffScale q a inv2 t0_E
    let α_E := nthRootIter q a R0 S0 C_E two w0_E u0 k
    let U_E := nthRootInvIter q a R0 S0 C_E two w0_E u0 k
    let α_E_inv := coeffScale q a two U_E
    Γ ⊢[PRAAx] coeffScale q a one α_E ≐ α_E ⋏
      coeffScale q a one α_E_inv ≐ α_E_inv ⋏
      coeffMul q a R0 S0 α_E α_E ≐ C_E ⋏
      coeffMul q a R0 S0 α_E α_E_inv ≐ unitE ⋏
      coeffScale p a one α_E ≐ coeffScale p a one w0 := by
  intro q R0 unitE C_E w0_E t0_E u0 α_E U_E α_E_inv
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have ha1 := le_trans Common.one_le_two ha
  have hR0 : Γ ⊢[PRAAx] lt R0 (pw q a) := generator_relation_lt q a _ posq
  let r1 := generatorRelation p a (residueVector p a A)
  let r1_sub := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  let x1 := pairT (pairT p a) (packedEvalData p a r1_sub T0 (basis p a one) a)
  let φ := composeBody projectBody packedEvalBody
  have hr1_sub : Γ ⊢[PRAAx] lt r1_sub (pw p a) := generator_relation_lt p a _ posp
  have hr_eq := generatorRelation_one_eq_residue p a N A hp ha haN
  have hom : Γ ⊢[PRAAx] coeffHom φ q a R0 S0 p a r1_sub T0 x1 :=
    tower_base_residue_hom p q a N A S0 T0 hp hq hd ha haN
  have hbasis_q : Γ ⊢[PRAAx] coeffScale q a δ (basis q a zero) ≐ coeffScale q a δ unitE :=
    scalar_right_congr q a δ (MonicCoefficients.unit_basis q a R0 S0 hq ha1 hR0).eqSymm
  have hbasis_p : Γ ⊢[PRAAx] coeffScale p a δ (basis p a zero) ≐
      coeffScale p a δ (coeffUnit p a r1_sub T0) :=
    scalar_right_congr p a δ (MonicCoefficients.unit_basis p a r1_sub T0 hp ha1 hr1_sub).eqSymm
  have hC_img : Γ ⊢[PRAAx] coeffScale p a one C_E ≐ coeffNeg p a (coeffScale p a δ (basis p a zero)) :=
    (e_res_eval_eq_scale p N A a T0 C_E hp ha).eqSymm.eqTrans
      ((coeff_map_neg φ q a R0 S0 p a r1_sub T0 x1 (coeffScale q a δ (basis q a zero))
        hq ha1 hR0 hp ha1 hr1_sub hom).eqTrans
        (coeffNeg_congr p a
          ((congrInst2 φ hbasis_q (.eqRefl x1)).eqTrans
            ((coeff_map_scale_of_hom φ q a R0 S0 p a r1_sub T0 x1 δ unitE
              hq ha1 hR0 hp ha1 hr1_sub hom).eqTrans
              ((scalar_right_congr p a δ hom.andE₂.andE₁).eqTrans hbasis_p.eqSymm)))))
  have hw0_sq' : Γ ⊢[PRAAx] coeffMul p a r1 T0 w0 w0 ≐ coeffScale p a one C_E :=
    hw0_sq.eqTrans hC_img.eqSymm
  have hC_red : Γ ⊢[PRAAx] coeffScale q a one C_E ≐ C_E := coeff_neg_red q a _ posq
  have hLift := tower_e_square_root p k N A a S0 T0 C_E inv2 w0 t0 hp hk ha haN hC_red h2inv hw0_sq' ht0
  have hinv_red : Γ ⊢[PRAAx] coeffScale q a one α_E_inv ≐ α_E_inv :=
    coeff_scale_one_scale q a two U_E posq
  have hα_inv : Γ ⊢[PRAAx] coeffMul q a R0 S0 α_E α_E_inv ≐ unitE :=
    (coeff_scalar_right q a R0 S0 two α_E U_E posq ha1).eqTrans
      ((coeff_scalar_left q a R0 S0 two α_E U_E posq).eqSymm.eqTrans hLift.andE₂.andE₂.andE₂.andE₁)
  exact .andI hLift.andE₁ (.andI hinv_red (.andI hLift.andE₂.andE₂.andE₁
    (.andI hα_inv hLift.andE₂.andE₂.andE₂.andE₂)))

end ResidueToBaseHensel

section TowerEmbeddings

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Embed an `H`-th root of unity lifted from `k = (ℤ/p)[ȳ]/(f₀)` into `Z_𝒜 ∈ 𝒜'` along the
Hensel embedding `tower_inclusion_unit`, preserving `Z_𝒜^H = 1`, `separatedPowers`, and
compatibility with `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)`. -/
theorem tower_root_of_unity_embed
    (p k F G N A D I E a S S0 T T₀ U0 V S₂ s m_frob H H_inv Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (sepk :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r1 T₀ (packedDeriv p a r1 T₀ (basis p a one) (succ a) A)
          (packedEval p a r1 T₀ (basis p a one) a s) ≐ coeffUnit p a r1 T₀)
    (hm : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m_frob) ≐ basis p a one)
    (hH : Γ ⊢[PRAAx] le one H) (hHinv : Γ ⊢[PRAAx] rem (H * H_inv) p ≐ one)
    (sep_k :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 T₀ Z_k H) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let w0 := coeffScale q a one Z_k
    let Z_E := nthRootIter q a R0 S0 (coeffUnit q a R0 S0) H w0 (coeffScale q a H_inv w0) k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let Z_𝒜 := packedEval q F R S W a Z_E
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
    Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a) ⋏
      coeffScale q F one Z_𝒜 ≐ Z_𝒜 ⋏
      coeffPower q F R S Z_𝒜 H ≐ coeffUnit q F R S ⋏
      separatedPowers q F R S Z_𝒜 H ⋏
      inst2 (composeBody projectBody packedEvalBody) Z_𝒜 xI ≐ packedEval p G rI T wI a Z_k := by
  intro q R0 w0 Z_E R u0 W Z_𝒜 rI xI wI
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp.andE₁) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have ha1 := le_trans Common.one_le_two ha
  have hG1 := le_trans Common.one_le_two hG
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hrI : Γ ⊢[PRAAx] lt rI (pw p G) := generator_relation_lt p G _ posp
  have hD : Γ ⊢[PRAAx] le one D := le_trans hI (le_congr (.eqRefl I) hIE (le_add_right I E))
  have hIE_1 : Γ ⊢[PRAAx] one + pred D ≐ D :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred D ≐ succ (pred D)).eqTrans (Common.pos_of_one_le hD).eqSymm
  have hsep_E := tower_e_separated_powers p k N A a S0 T₀ H H_inv Z_k
    h2p hk ha (le_of_lt haN) hH hHinv sep_k
  have hom_emb := tower_inclusion_unit p k F N A D (pred D) a S S0 T₀ U0 V S₂ s
    h2p hk hF hFD size ha hIE_1 haN hA1 high inv sepk
  have hZ_red : Γ ⊢[PRAAx] coeffScale q F one Z_𝒜 ≐ Z_𝒜 :=
    monic_eval_reduced q F R S W a Z_E posq
  have hsep_𝒜 : Γ ⊢[PRAAx] separatedPowers q F R S Z_𝒜 H := by
    have hbody := map_separated_powers packedEvalBody q a R0 S0 q F R S
      (packedEvalData q F R S W a) Z_E H hom_emb hsep_E
    have hZ_at : Γ ⊢[PRAAx] inst2 packedEvalBody Z_E (packedEvalData q F R S W a) ≐ Z_𝒜 :=
      monic_eval_at q F R S W a Z_E
    ipra_rw [hZ_at] at hbody using [subst_separatedPowers]
    exact hbody
  have hres_sq := tower_inclusion_residue_square_unit p k F G N A D I E a S T T₀ U0 V S₂ s m_frob Z_E
    hp hk hF hFD size hG hGI hI hIE ha haN hA1 high inv sepk hm hFrob
  have hZ_k_eq := (tower_e_root_of_unity p k N A a S0 T₀ H H_inv Z_k h2p hk ha (le_of_lt haN)
    hH hHinv sep_k.andE₁).andE₂.andE₂.andE₂
  have hZ_sv : Γ ⊢[PRAAx] scalarVector p a one Z_E ≐ scalarVector p a one Z_k := by
    rw [← CoordinateCoefficients.coordinate_scale, ← CoordinateCoefficients.coordinate_scale]
    exact hZ_k_eq
  have hres_eq : Γ ⊢[PRAAx] packedEval p G rI T wI a Z_E ≐ packedEval p G rI T wI a Z_k := by
    refine packed_eval_entries p G rI T wI a Z_E Z_k posp ?_
    ipra_enter [hi] with [posp, hZ_sv] using [subst_scalarVector, subst_entry]
    have h1 := scalar_vector_at (Syn.shift p) (Syn.shift a) one (Syn.shift Z_E) (var 0) hi
    have h2 := scalar_vector_at (Syn.shift p) (Syn.shift a) one (Syn.shift Z_k) (var 0) hi
    have he := entry_congr hZ_sv (.eqRefl (var 0))
    exact (congrAp2 remF (one_mul _).eqSymm (.eqRefl _)).eqTrans
      ((h1.eqSymm.eqTrans (he.eqTrans h2)).eqTrans (congrAp2 remF (one_mul _) (.eqRefl _)))
  exact .andI hom_emb (.andI hZ_red (.andI hsep_𝒜.andE₁ (.andI hsep_𝒜 (hres_sq.eqTrans hres_eq))))

/-- Embed a square root of `-δ` lifted from `k = (ℤ/p)[ȳ]/(f₀)` into `α_𝒜 ∈ 𝒜'`,
giving `α_𝒜² = -(δ • 1)`, `α_𝒜 · α_𝒜_inv = 1`, and residue `w0` modulo `(p, X)`. -/
theorem tower_square_root_embed
    (p k F N A D E a S S0 T₀ U0 V S₂ s δ inv2 w0 t0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (sepk :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r1 T₀ (packedDeriv p a r1 T₀ (basis p a one) (succ a) A)
          (packedEval p a r1 T₀ (basis p a one) a s) ≐ coeffUnit p a r1 T₀)
    (h2inv : Γ ⊢[PRAAx] rem (two * inv2) p ≐ one)
    (hw0_sq :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] coeffMul p a r1 T₀ w0 w0 ≐ coeffNeg p a (coeffScale p a δ (basis p a zero)))
    (ht0 :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] coeffMul p a r1 T₀ w0 t0 ≐ coeffUnit p a r1 T₀) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let C_E := coeffNeg q a (coeffScale q a δ (basis q a zero))
    let w0_E := coeffScale q a one w0
    let t0_E := coeffScale q a one t0
    let u0_sq := coeffScale q a inv2 t0_E
    let α_E := nthRootIter q a R0 S0 C_E two w0_E u0_sq k
    let U_E := nthRootInvIter q a R0 S0 C_E two w0_E u0_sq k
    let α_E_inv := coeffScale q a two U_E
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let α_𝒜 := packedEval q F R S W a α_E
    let α_𝒜_inv := packedEval q F R S W a α_E_inv
    let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
    let x1 := pairT (pairT p F) (packedEvalData p a r1 T₀ (basis p a one) F)
    Γ ⊢[PRAAx] coeffScale q F one α_𝒜 ≐ α_𝒜 ⋏
      coeffScale q F one α_𝒜_inv ≐ α_𝒜_inv ⋏
      coeffMul q F R S α_𝒜 α_𝒜 ≐ coeffNeg q F (coeffScale q F δ (coeffUnit q F R S)) ⋏
      coeffMul q F R S α_𝒜 α_𝒜_inv ≐ coeffUnit q F R S ⋏
      inst2 (composeBody projectBody packedEvalBody) α_𝒜 x1 ≐ coeffScale p a one w0 := by
  intro q R0 C_E w0_E t0_E u0_sq α_E U_E α_E_inv R u0 W α_𝒜 α_𝒜_inv r1 x1
  let unitE := coeffUnit q a R0 S0
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have ha1 := le_trans Common.one_le_two ha
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hR0 : Γ ⊢[PRAAx] lt R0 (pw q a) := generator_relation_lt q a _ posq
  have hαE := tower_e_neg_scalar_sqrt p k N A a S0 T₀ δ inv2 w0 t0 hp hk ha (le_of_lt haN) h2inv hw0_sq ht0
  have hom_emb := tower_inclusion_unit p k F N A D E a S S0 T₀ U0 V S₂ s
    hp hk hF hFD size ha hIE haN hA1 high inv sepk
  let xW := packedEvalData q F R S W a
  have hα_red : Γ ⊢[PRAAx] coeffScale q F one α_𝒜 ≐ α_𝒜 := monic_eval_reduced q F R S W a α_E posq
  have hinv_red : Γ ⊢[PRAAx] coeffScale q F one α_𝒜_inv ≐ α_𝒜_inv :=
    monic_eval_reduced q F R S W a α_E_inv posq
  have hC_emb : Γ ⊢[PRAAx] packedEval q F R S W a C_E ≐
      coeffNeg q F (coeffScale q F δ (coeffUnit q F R S)) :=
    (monic_eval_at q F R S W a C_E).eqSymm.eqTrans
      ((coeff_map_neg packedEvalBody q a R0 S0 q F R S xW (coeffScale q a δ (basis q a zero))
        hq ha1 hR0 hq hF1 hR hom_emb).eqTrans
        (coeffNeg_congr q F
          ((congrInst2 packedEvalBody
              (scalar_right_congr q a δ (MonicCoefficients.unit_basis q a R0 S0 hq ha1 hR0).eqSymm)
              (.eqRefl xW)).eqTrans
            ((coeff_map_scale_of_hom packedEvalBody q a R0 S0 q F R S xW δ unitE
              hq ha1 hR0 hq hF1 hR hom_emb).eqTrans
              (scalar_right_congr q F δ hom_emb.andE₂.andE₁)))))
  have hα_sq : Γ ⊢[PRAAx] coeffMul q F R S α_𝒜 α_𝒜 ≐
      coeffNeg q F (coeffScale q F δ (coeffUnit q F R S)) :=
    (mul_pair_congr q F R S (monic_eval_at q F R S W a α_E).eqSymm
      (monic_eval_at q F R S W a α_E).eqSymm).eqTrans
      ((coeff_map_mul packedEvalBody q a R0 S0 q F R S xW α_E α_E hom_emb).eqSymm.eqTrans
        ((congrInst2 packedEvalBody hαE.andE₂.andE₂.andE₁ (.eqRefl xW)).eqTrans
          ((monic_eval_at q F R S W a C_E).eqTrans hC_emb)))
  have hα_inv : Γ ⊢[PRAAx] coeffMul q F R S α_𝒜 α_𝒜_inv ≐ coeffUnit q F R S :=
    (mul_pair_congr q F R S (monic_eval_at q F R S W a α_E).eqSymm
      (monic_eval_at q F R S W a α_E_inv).eqSymm).eqTrans
      ((coeff_map_mul packedEvalBody q a R0 S0 q F R S xW α_E α_E_inv hom_emb).eqSymm.eqTrans
        ((congrInst2 packedEvalBody hαE.andE₂.andE₂.andE₂.andE₁ (.eqRefl xW)).eqTrans hom_emb.andE₂.andE₁))
  have hres := tower_inclusion_residue_of_unit p k F N A D E a S T₀ U0 V S₂ s α_E
    hp hk hF hFD size ha hIE haN hA1 high inv sepk
  exact .andI hα_red (.andI hinv_red (.andI hα_sq (.andI hα_inv
    (hres.eqTrans hαE.andE₂.andE₂.andE₂.andE₂))))

/-- Complete ramified quadratic tower base constructed directly from a residue-field
square root `(w0, t0)` of `-δ` in `k = (ℤ/p)[ȳ]/(f₀)` (`p` odd, `D = I + I`, `rem (D · dInv) q = 1`):
lifts `(w0, t0)` to a unit pair `(b_π, c_π)` in `E`, adjusts `Xtilde = t · X` so `Xtilde^D = p • (-C_emb²)`,
and produces `P = -(B_emb · Xtilde^I)` satisfying `P² = -p`, `B_emb · Xtilde^I = -P`, and `B_emb² = -(δ • 1)`. -/
theorem tower_ramified_quadratic_of_residue_sqrt
    (p k F N A D I E a S S0 T S₂ s δ inv2 w0 t0 dInv : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D) (hID : Γ ⊢[PRAAx] I + I ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hDd : Γ ⊢[PRAAx] rem (D * dInv) (pw p k) ≐ one)
    (h2inv : Γ ⊢[PRAAx] rem (two * inv2) p ≐ one)
    (hw0_sq :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] coeffMul p a r1 T w0 w0 ≐ coeffNeg p a (coeffScale p a δ (basis p a zero)))
    (ht0 :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] coeffMul p a r1 T w0 t0 ≐ coeffUnit p a r1 T)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let C_E := coeffNeg q a (coeffScale q a δ (basis q a zero))
    let w0_E := coeffScale q a one w0
    let t0_E := coeffScale q a one t0
    let u0_sq := coeffScale q a inv2 t0_E
    let b_pi := nthRootIter q a R0 S0 C_E two w0_E u0_sq k
    let c_pi := coeffScale q a two (nthRootInvIter q a R0 S0 C_E two w0_E u0_sq k)
    let u_E := coeffNeg q a (coeffMul q a R0 S0 c_pi c_pi)
    let v_E := coeffNeg q a (coeffMul q a R0 S0 b_pi b_pi)
    let U0 := packedEval q F zero zero (basis q F one) a u_E
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let w0_u := packedEval q F zero zero Y a v_E
    let d := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S U0 w0_u)
    let tY := packedEval q F R S Y (E * a) (scalarQuotient q S₂ N A a d (E * a))
    let H := packedEval q F R S Y a (residueCofactor p q S₂ N A a d (E * a))
    let m := coeffMul q F R S tY X
    let G := geometric q F R S m D
    let h₂ := coeffAdd q F (coeffMul q F R S H G) (coeffMul q F R S (coeffPower q F R S tY D) U0)
    let V0 := coeffMul q F R S (coeffMul q F R S w0_u G) (geometric q F R S (coeffScale q F p h₂) k)
    let u0 := packedEval q F R S Y a s
    let W := newtonRoot q F R S (succ a) A Y u0 (D * k)
    let B_emb := packedEval q F R S W a b_pi
    let C_emb := packedEval q F R S W a c_pi
    let U1 := packedEval q F R S W a u_E
    let V1 := packedEval q F R S W a v_E
    let c := coeffMul q F R S U1 V0
    let cInv := coeffMul q F R S V1 U0
    let diff := coeffSub q F (coeffUnit q F R S) c
    let b0 := towerCofactor p q F R S S₂ N A a one E a V0 diff
    let a0 := coeffMul q F R S cInv b0
    let t := dthRootT q F R S D dInv cInv X a0 (D * k)
    let tInv := coeffMul q F R S (coeffPower q F R S t (pred D)) cInv
    let Xtilde := coeffMul q F R S t X
    let P := coeffNeg q F (coeffMul q F R S B_emb (coeffPower q F R S Xtilde I))
    Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a) ⋏
      coeffScale q F one t ≐ t ⋏
      coeffScale q F one tInv ≐ tInv ⋏
      coeffMul q F R S t tInv ≐ coeffUnit q F R S ⋏
      coeffMul q F R S tInv Xtilde ≐ X ⋏
      coeffPower q F R S Xtilde D ≐
        coeffScale q F p (coeffNeg q F (coeffMul q F R S C_emb C_emb)) ⋏
      coeffScale q F one P ≐ P ⋏
      coeffMul q F R S P P ≐ coeffNeg q F (coeffScale q F p (coeffUnit q F R S)) ⋏
      coeffMul q F R S B_emb (coeffPower q F R S Xtilde I) ≐ coeffNeg q F P ⋏
      coeffMul q F R S B_emb B_emb ≐ coeffNeg q F (coeffScale q F δ (coeffUnit q F R S)) := by
  intro q R0 C_E w0_E t0_E u0_sq b_pi c_pi
    u_E v_E U0 R Y X w0_u d tY H m G h₂ V0 u0 W B_emb C_emb U1 V1
    c cInv diff b0 a0 t tInv Xtilde P
  let unitE := coeffUnit q a R0 S0
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have ha1 := le_trans Common.one_le_two ha
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hR0 : Γ ⊢[PRAAx] lt R0 (pw q a) := generator_relation_lt q a _ posq
  have hαE := tower_e_neg_scalar_sqrt p k N A a S0 T δ inv2 w0 t0
    hp hk ha (le_of_lt haN) h2inv hw0_sq ht0
  have hbc_E : Γ ⊢[PRAAx] coeffMul q a R0 S0 b_pi c_pi ≐ unitE := hαE.andE₂.andE₂.andE₂.andE₁
  have hbase := tower_ramified_quadratic_unit p k F N A D I E a S S0 T S₂ s b_pi c_pi dInv
    hp hk hF hFD size ha hIE hID haN hA1 high hDd hbc_E sepk
  have hom_emb := hbase.andE₁
  let xW := packedEvalData q F R S W a
  have hC_emb : Γ ⊢[PRAAx] packedEval q F R S W a C_E ≐
      coeffNeg q F (coeffScale q F δ (coeffUnit q F R S)) :=
    (monic_eval_at q F R S W a C_E).eqSymm.eqTrans
      ((coeff_map_neg packedEvalBody q a R0 S0 q F R S xW (coeffScale q a δ (basis q a zero))
        hq ha1 hR0 hq hF1 hR hom_emb).eqTrans
        (coeffNeg_congr q F
          ((congrInst2 packedEvalBody
              (scalar_right_congr q a δ (MonicCoefficients.unit_basis q a R0 S0 hq ha1 hR0).eqSymm)
              (.eqRefl xW)).eqTrans
            ((coeff_map_scale_of_hom packedEvalBody q a R0 S0 q F R S xW δ unitE
              hq ha1 hR0 hq hF1 hR hom_emb).eqTrans
              (scalar_right_congr q F δ hom_emb.andE₂.andE₁)))))
  have hBB : Γ ⊢[PRAAx] coeffMul q F R S B_emb B_emb ≐
      coeffNeg q F (coeffScale q F δ (coeffUnit q F R S)) :=
    (mul_pair_congr q F R S (monic_eval_at q F R S W a b_pi).eqSymm
      (monic_eval_at q F R S W a b_pi).eqSymm).eqTrans
      ((coeff_map_mul packedEvalBody q a R0 S0 q F R S xW b_pi b_pi hom_emb).eqSymm.eqTrans
        ((congrInst2 packedEvalBody hαE.andE₂.andE₂.andE₁ (.eqRefl xW)).eqTrans
          ((monic_eval_at q F R S W a C_E).eqTrans hC_emb)))
  exact .andI hbase.andE₁ (.andI hbase.andE₂.andE₁ (.andI hbase.andE₂.andE₂.andE₁
    (.andI hbase.andE₂.andE₂.andE₂.andE₁ (.andI hbase.andE₂.andE₂.andE₂.andE₂.andE₁
      (.andI hbase.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
        (.andI hbase.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
          (.andI hbase.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
            (.andI hbase.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ hBB))))))))

end TowerEmbeddings

#print axioms e_res_eval_eq_scale
#print axioms e_residue_zero_multiple
#print axioms tower_e_unit_lift
#print axioms tower_e_root_of_unity
#print axioms tower_e_separated_at
#print axioms tower_e_separated_powers
#print axioms tower_e_square_root
#print axioms tower_e_neg_scalar_sqrt
#print axioms tower_root_of_unity_embed
#print axioms tower_square_root_embed
#print axioms tower_ramified_quadratic_of_residue_sqrt

end LeanProofs.IPRA.Algebra.FiniteSeries
