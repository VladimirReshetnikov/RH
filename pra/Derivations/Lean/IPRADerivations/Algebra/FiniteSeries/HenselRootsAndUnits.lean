import IPRADerivations.Algebra.FiniteSeries.HenselNewtonLift
import IPRADerivations.Algebra.FiniteSeries.CoefficientMap

/-! # Functoriality of Hensel lifts, geometric unit lifting, `d`-th roots, and roots of unity

General algebraic extensions of `HenselNewtonLift` over `[Coefficients]`, `[ModularCoefficients]`,
`[UnitalCoefficients]` (with zero `GRH` dependencies and no monic quotient imports):

- **Section 1 (`HomFunctoriality`)**: Commutation of any coefficient algebra homomorphism `coeffHom`
  with scalar scaling, negation, subtraction, packed polynomial evaluation, packed formal
  derivatives, Newton–Schulz iterates, and constructive Hensel lifts (`hom_preserves_hensel_root`,
  `hom_hensel_root_eq_unique`).
- **Section 2 (`GeometricUnitLift`)**: Geometric-series inversion for `1 - N` and `1 + N` when `N^t = 0`,
  homomorphism naturality of geometric sums (`coeff_map_geometric`), the finite Nakayama lemma
  (`nakayama_zero_of_mul_sub`, `nakayama_zero_of_fixed`), and lifting approximate inverses to exact
  units (`unit_lift_of_nilpotent_defect`, `unit_lift_of_add_defect`).
- **Section 3 (`NthRootHensel`)**: Dedicated division-free Hensel/Newton lifting and uniqueness for
  `W^d = C` over any commutative coefficient algebra (`nth_root_hensel_exact`,
  `nth_root_hensel_unique`), avoiding any polynomial array allocation, plus homomorphism functoriality
  of `nthRootIter` / `nthRootInvIter`.
- **Section 4 (`RootsOfUnityAndUniformizer`)**: General arithmetic applications modulo nilpotent
  ideals, `p^k`, and uniformizer relations `X^e = p • U0`: `d`-th roots of `1 + z · a0` with
  explicit inverse (`hensel_nth_root_of_one_add`), uniformizer normalization
  (`parameter_uniformizer_normalize`), Teichmüller / `H`-th roots of unity with multiplicativity and
  separated powers (`hensel_root_of_unity`, `hensel_root_of_unity_separated`, `padic_root_of_unity`,
  `parameter_root_of_unity`, `parameter_root_of_unity_separated`), and `p`-adic/parameter square roots
  (`padic_square_root`, `parameter_square_root`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Homomorphism Functoriality -/

section HomFunctoriality

/-- Any `coeffHom` between unital coefficient algebras preserves coordinate reduction `1 • A`. -/
theorem coeff_map_scale_one [Coefficients] [UnitalCoefficients]
    (φ : PTm 2) (q F R S q' F' R' S' x A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (coeffScale q F one A) x ≐
      coeffScale q' F' one (inst2 φ A x) := by
  refine (congrInst2 φ (UnitalCoefficients.unit_action q F R S A hq hF hR).eqSymm (.eqRefl x)).eqTrans ?_
  refine (coeff_map_mul φ q F R S q' F' R' S' x (coeffUnit q F R S) A hom).eqTrans ?_
  exact (mul_pair_congr q' F' R' S' hom.andE₂.andE₁ (.eqRefl (inst2 φ A x))).eqTrans
    (UnitalCoefficients.unit_action q' F' R' S' (inst2 φ A x) hq' hF' hR')

variable [Coefficients] [ModularCoefficients] [UnitalCoefficients]

/-- Any `coeffHom` between modular unital coefficient algebras commutes with scalar multiplication
by any natural scalar `c`. -/
theorem coeff_map_scale_of_hom (φ : PTm 2) (q F R S q' F' R' S' x c A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (coeffScale q F c A) x ≐
      coeffScale q' F' c (inst2 φ A x) := by
  have pos := le_trans Common.one_le_two hq
  have pos' := le_trans Common.one_le_two hq'
  ipra_induct c using [subst_inst2, subst_coeffScale]
  · refine (congrInst2 φ (coeff_scale_zero q F A pos) (.eqRefl x)).eqTrans ?_
    exact hom.andE₁.eqTrans (coeff_scale_zero q' F' (inst2 φ A x) pos').eqSymm
  · ipra_step [ih] with [hq, hF, hR, hq', hF', hR', pos, pos', hom] using
      [subst_coeffHom, subst_inst2, subst_coeffScale, pw]
    ipra_scope k sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
      q'1 := q', F'1 := F', R'1 := R', S'1 := S', x1 := x, A1 := A]
    have hsucc : Δ ⊢[PRAAx] succ k ≐ k + one := by ipra_ring
    have hL1 : Δ ⊢[PRAAx] coeffScale q1 F1 (succ k) A1 ≐
        coeffAdd q1 F1 (coeffScale q1 F1 k A1) (coeffScale q1 F1 one A1) :=
      (coeff_scale_congr_scalar q1 F1 A1 hsucc).eqTrans (scalar_add_vec q1 F1 k one A1 pos)
    have hL2 : Δ ⊢[PRAAx] inst2 φ (coeffScale q1 F1 (succ k) A1) x1 ≐
        coeffAdd q'1 F'1 (inst2 φ (coeffScale q1 F1 k A1) x1) (inst2 φ (coeffScale q1 F1 one A1) x1) :=
      (congrInst2 φ hL1 (.eqRefl x1)).eqTrans (coeff_map_add φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 _ _ hom)
    have hOne := coeff_map_scale_one φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 A1 hq hF hR hq' hF' hR' hom
    have hR2 : Δ ⊢[PRAAx] coeffAdd q'1 F'1 (coeffScale q'1 F'1 k (inst2 φ A1 x1))
          (coeffScale q'1 F'1 one (inst2 φ A1 x1)) ≐
        coeffScale q'1 F'1 (succ k) (inst2 φ A1 x1) :=
      (scalar_add_vec q'1 F'1 k one (inst2 φ A1 x1) pos').eqSymm.eqTrans
        (coeff_scale_congr_scalar q'1 F'1 (inst2 φ A1 x1) hsucc.eqSymm)
    exact hL2.eqTrans ((sum_congr q'1 F'1 ih hOne).eqTrans hR2)

/-- Any `coeffHom` preserves modular negation `coeffNeg` (with no divisibility assumption between
moduli). -/
theorem coeff_map_neg (φ : PTm 2) (q F R S q' F' R' S' x A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (coeffNeg q F A) x ≐ coeffNeg q' F' (inst2 φ A x) := by
  have pos := le_trans Common.one_le_two hq
  have pos' := le_trans Common.one_le_two hq'
  let φA := inst2 φ A x
  let φNegA := inst2 φ (coeffNeg q F A) x
  have hRedNeg : Γ ⊢[PRAAx] coeffScale q' F' one φNegA ≐ φNegA :=
    (coeff_map_scale_one φ q F R S q' F' R' S' x (coeffNeg q F A) hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (congrInst2 φ (coeff_neg_red q F A pos) (.eqRefl x))
  have hNegOne : Γ ⊢[PRAAx] coeffNeg q F (coeffScale q F one A) ≐ coeffNeg q F A :=
    (scale_mul q F (pred q) one A pos).eqTrans
      (coeff_scale_congr_scalar q F A (Common.mul_one_right (pred q)))
  have hSumSrc : Γ ⊢[PRAAx] coeffAdd q F (coeffScale q F one A) (coeffNeg q F A) ≐ coeffZero q F :=
    (sum_congr q F (.eqRefl (coeffScale q F one A)) hNegOne.eqSymm).eqTrans
      (coeff_add_neg_of_red q F (coeffScale q F one A) pos (coeff_scale_one_scale q F one A pos))
  have hSumTgt : Γ ⊢[PRAAx] coeffAdd q' F' (coeffScale q' F' one φA) φNegA ≐ coeffZero q' F' :=
    (sum_congr q' F' (coeff_map_scale_one φ q F R S q' F' R' S' x A hq hF hR hq' hF' hR' hom).eqSymm
        (.eqRefl φNegA)).eqTrans
      ((coeff_map_add φ q F R S q' F' R' S' x (coeffScale q F one A) (coeffNeg q F A) hom).eqSymm.eqTrans
        ((congrInst2 φ hSumSrc (.eqRefl x)).eqTrans hom.andE₁))
  have hNegOneTgt : Γ ⊢[PRAAx] coeffNeg q' F' (coeffScale q' F' one φA) ≐ coeffNeg q' F' φA :=
    (scale_mul q' F' (pred q') one φA pos').eqTrans
      (coeff_scale_congr_scalar q' F' φA (Common.mul_one_right (pred q')))
  have hInvLeft : Γ ⊢[PRAAx] coeffAdd q' F' (coeffNeg q' F' φA) (coeffScale q' F' one φA) ≐
      coeffZero q' F' :=
    (add_comm_vec q' F' (coeffNeg q' F' φA) (coeffScale q' F' one φA)).eqTrans
      ((sum_congr q' F' (.eqRefl (coeffScale q' F' one φA)) hNegOneTgt.eqSymm).eqTrans
        (coeff_add_neg_of_red q' F' (coeffScale q' F' one φA) pos'
          (coeff_scale_one_scale q' F' one φA pos')))
  have hLeft : Γ ⊢[PRAAx] coeffAdd q' F' (coeffNeg q' F' φA)
        (coeffAdd q' F' (coeffScale q' F' one φA) φNegA) ≐ φNegA :=
    (add_assoc_vec q' F' (coeffNeg q' F' φA) (coeffScale q' F' one φA) φNegA pos').eqSymm.eqTrans
      ((sum_congr q' F' hInvLeft (.eqRefl φNegA)).eqTrans (coeff_zero_add_of_red q' F' φNegA pos' hRedNeg))
  have hRight : Γ ⊢[PRAAx] coeffAdd q' F' (coeffNeg q' F' φA)
        (coeffAdd q' F' (coeffScale q' F' one φA) φNegA) ≐ coeffNeg q' F' φA :=
    (sum_congr q' F' (.eqRefl (coeffNeg q' F' φA)) hSumTgt).eqTrans
      (coeff_add_zero_of_red q' F' (coeffNeg q' F' φA) pos' (coeff_neg_red q' F' φA pos'))
  exact hLeft.eqSymm.eqTrans hRight

/-- Any `coeffHom` preserves modular subtraction `coeffSub`. -/
theorem coeff_map_sub (φ : PTm 2) (q F R S q' F' R' S' x A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (coeffSub q F A B) x ≐
      coeffSub q' F' (inst2 φ A x) (inst2 φ B x) :=
  (coeff_map_add φ q F R S q' F' R' S' x A (coeffNeg q F B) hom).eqTrans
    (sum_congr q' F' (.eqRefl (inst2 φ A x))
      (coeff_map_neg φ q F R S q' F' R' S' x B hq hF hR hq' hF' hR' hom))

/-- Any `coeffHom` commutes with packed polynomial evaluation `packedEval`. -/
theorem coeff_map_packedEval (φ : PTm 2) (q F R S q' F' R' S' x X M A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (packedEval q F R S X M A) x ≐
      packedEval q' F' R' S' (inst2 φ X x) M A := by
  refine coeff_map_sum φ packedEvalTerm packedEvalTerm q F R S q' F' R' S' x M
    (crossData q F R S X A zero) (crossData q' F' R' S' (inst2 φ X x) A zero) hom ?_
  ipra_enter [_hi] with [hq, hF, hR, hq', hF', hR', hom] using
    [subst_crossData, subst_inst2, subst_entry, pw]
  ipra_scope i sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
    q'1 := q', F'1 := F', R'1 := R', S'1 := S', x1 := x, X1 := X, M1 := M, A1 := A]
  refine (congrInst2 φ (monic_eval_term q1 F1 R1 S1 X1 A1 i) (.eqRefl x1)).eqTrans ?_
  refine (coeff_map_scale_of_hom φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 (entry A1 i)
    (coeffPower q1 F1 R1 S1 X1 i) hq hF hR hq' hF' hR' hom).eqTrans ?_
  exact (scalar_right_congr q'1 F'1 (entry A1 i)
      (coeff_map_power φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 X1 i hom)).eqTrans
    (monic_eval_term q'1 F'1 R'1 S'1 (inst2 φ X1 x1) A1 i).eqSymm

/-- Any `coeffHom` commutes with packed formal derivative `packedDeriv`. -/
theorem coeff_map_packedDeriv (φ : PTm 2) (q F R S q' F' R' S' x X M A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (packedDeriv q F R S X M A) x ≐
      packedDeriv q' F' R' S' (inst2 φ X x) M A := by
  refine coeff_map_sum φ packedDerivTerm packedDerivTerm q F R S q' F' R' S' x M
    (crossData q F R S X A zero) (crossData q' F' R' S' (inst2 φ X x) A zero) hom ?_
  ipra_enter [_hi] with [hq, hF, hR, hq', hF', hR', hom] using
    [subst_crossData, subst_inst2, subst_entry, pw]
  ipra_scope i sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
    q'1 := q', F'1 := F', R'1 := R', S'1 := S', x1 := x, X1 := X, M1 := M, A1 := A]
  refine (congrInst2 φ (packed_deriv_term q1 F1 R1 S1 X1 A1 i) (.eqRefl x1)).eqTrans ?_
  refine (coeff_map_scale_of_hom φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 (i * entry A1 i)
    (coeffPower q1 F1 R1 S1 X1 (pred i)) hq hF hR hq' hF' hR' hom).eqTrans ?_
  exact (scalar_right_congr q'1 F'1 (i * entry A1 i)
      (coeff_map_power φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 X1 (pred i) hom)).eqTrans
    (packed_deriv_term q'1 F'1 R'1 S'1 (inst2 φ X1 x1) A1 i).eqSymm

/-- Any `coeffHom` commutes with one Newton root update step `newtonNextRoot`. -/
theorem coeff_map_newtonNextRoot (φ : PTm 2) (q F R S q' F' R' S' x M A w u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (newtonNextRoot q F R S M A w u) x ≐
      newtonNextRoot q' F' R' S' M A (inst2 φ w x) (inst2 φ u x) := by
  refine (coeff_map_sub φ q F R S q' F' R' S' x w
    (coeffMul q F R S u (packedEval q F R S w M A)) hq hF hR hq' hF' hR' hom).eqTrans ?_
  refine coeffSub_congr q' F' (.eqRefl (inst2 φ w x)) ?_
  refine (coeff_map_mul φ q F R S q' F' R' S' x u (packedEval q F R S w M A) hom).eqTrans ?_
  exact mul_pair_congr q' F' R' S' (.eqRefl (inst2 φ u x))
    (coeff_map_packedEval φ q F R S q' F' R' S' x w M A hq hF hR hq' hF' hR' hom)

/-- Any `coeffHom` commutes with one Schultz inverse update step `newtonNextInv`. -/
theorem coeff_map_newtonNextInv (φ : PTm 2) (q F R S q' F' R' S' x M A w u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (newtonNextInv q F R S M A w u) x ≐
      newtonNextInv q' F' R' S' M A (inst2 φ w x) (inst2 φ u x) := by
  let w' := newtonNextRoot q F R S M A w u
  have hw' := coeff_map_newtonNextRoot φ q F R S q' F' R' S' x M A w u hq hF hR hq' hF' hR' hom
  refine (coeff_map_mul φ q F R S q' F' R' S' x u _ hom).eqTrans ?_
  refine mul_pair_congr q' F' R' S' (.eqRefl (inst2 φ u x)) ?_
  refine (coeff_map_sub φ q F R S q' F' R' S' x _ _ hq hF hR hq' hF' hR' hom).eqTrans ?_
  refine coeffSub_congr q' F' ?_ ?_
  · exact (coeff_map_scale_of_hom φ q F R S q' F' R' S' x two (coeffUnit q F R S)
        hq hF hR hq' hF' hR' hom).eqTrans
      (scalar_right_congr q' F' two hom.andE₂.andE₁)
  · refine (coeff_map_mul φ q F R S q' F' R' S' x (packedDeriv q F R S w' M A) u hom).eqTrans ?_
    refine mul_pair_congr q' F' R' S' ?_ (.eqRefl (inst2 φ u x))
    exact (coeff_map_packedDeriv φ q F R S q' F' R' S' x w' M A hq hF hR hq' hF' hR' hom).eqTrans
      (packed_deriv_congr q' F' R' S' hw' (.eqRefl M) (.eqRefl A))

private theorem coeff_map_newton_both (φ : PTm 2) (q F R S q' F' R' S' x M A w0 u0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] (inst2 φ (newtonRoot q F R S M A w0 u0 s) x ≐
        newtonRoot q' F' R' S' M A (inst2 φ w0 x) (inst2 φ u0 x) s) ⋏
      (inst2 φ (newtonInv q F R S M A w0 u0 s) x ≐
        newtonInv q' F' R' S' M A (inst2 φ w0 x) (inst2 φ u0 x) s) := by
  ipra_induct s using [subst_inst2, subst_newtonRoot, subst_newtonInv]
  · exact .andI
      ((congrInst2 φ (newtonRoot_zero q F R S M A w0 u0) (.eqRefl x)).eqTrans
        (newtonRoot_zero q' F' R' S' M A (inst2 φ w0 x) (inst2 φ u0 x)).eqSymm)
      ((congrInst2 φ (newtonInv_zero q F R S M A w0 u0) (.eqRefl x)).eqTrans
        (newtonInv_zero q' F' R' S' M A (inst2 φ w0 x) (inst2 φ u0 x)).eqSymm)
  · ipra_step [ih] with [hq, hF, hR, hq', hF', hR', hom] using
      [subst_coeffHom, subst_inst2, subst_newtonRoot, subst_newtonInv, pw]
    ipra_scope k sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
      q'1 := q', F'1 := F', R'1 := R', S'1 := S', x1 := x, M1 := M, A1 := A, w01 := w0, u01 := u0]
    let rw := newtonRoot q1 F1 R1 S1 M1 A1 w01 u01 k
    let ru := newtonInv q1 F1 R1 S1 M1 A1 w01 u01 k
    let rwt := newtonRoot q'1 F'1 R'1 S'1 M1 A1 (inst2 φ w01 x1) (inst2 φ u01 x1) k
    let rut := newtonInv q'1 F'1 R'1 S'1 M1 A1 (inst2 φ w01 x1) (inst2 φ u01 x1) k
    have ihW := ih.andE₁
    have ihU := ih.andE₂
    have hw_step : Δ ⊢[PRAAx] newtonNextRoot q'1 F'1 R'1 S'1 M1 A1 (inst2 φ rw x1) (inst2 φ ru x1) ≐
        newtonNextRoot q'1 F'1 R'1 S'1 M1 A1 rwt rut := by
      ipra_rw [ihW, ihU] using [subst_newtonNextRoot]
    have hu_step : Δ ⊢[PRAAx] newtonNextInv q'1 F'1 R'1 S'1 M1 A1 (inst2 φ rw x1) (inst2 φ ru x1) ≐
        newtonNextInv q'1 F'1 R'1 S'1 M1 A1 rwt rut := by
      ipra_rw [ihW, ihU] using [subst_newtonNextInv]
    refine .andI ?_ ?_
    · exact (congrInst2 φ (newtonRoot_succ q1 F1 R1 S1 M1 A1 w01 u01 k) (.eqRefl x1)).eqTrans
        ((coeff_map_newtonNextRoot φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 M1 A1 rw ru
            hq hF hR hq' hF' hR' hom).eqTrans
          (hw_step.eqTrans (newtonRoot_succ q'1 F'1 R'1 S'1 M1 A1 (inst2 φ w01 x1) (inst2 φ u01 x1) k).eqSymm))
    · exact (congrInst2 φ (newtonInv_succ q1 F1 R1 S1 M1 A1 w01 u01 k) (.eqRefl x1)).eqTrans
        ((coeff_map_newtonNextInv φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 M1 A1 rw ru
            hq hF hR hq' hF' hR' hom).eqTrans
          (hu_step.eqTrans (newtonInv_succ q'1 F'1 R'1 S'1 M1 A1 (inst2 φ w01 x1) (inst2 φ u01 x1) k).eqSymm))

/-- Any `coeffHom` commutes with `newtonRoot`. -/
theorem coeff_map_newtonRoot (φ : PTm 2) (q F R S q' F' R' S' x M A w0 u0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (newtonRoot q F R S M A w0 u0 s) x ≐
      newtonRoot q' F' R' S' M A (inst2 φ w0 x) (inst2 φ u0 x) s :=
  (coeff_map_newton_both φ q F R S q' F' R' S' x M A w0 u0 s hq hF hR hq' hF' hR' hom).andE₁

/-- Any `coeffHom` commutes with `newtonInv`. -/
theorem coeff_map_newtonInv (φ : PTm 2) (q F R S q' F' R' S' x M A w0 u0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (newtonInv q F R S M A w0 u0 s) x ≐
      newtonInv q' F' R' S' M A (inst2 φ w0 x) (inst2 φ u0 x) s :=
  (coeff_map_newton_both φ q F R S q' F' R' S' x M A w0 u0 s hq hF hR hq' hF' hR' hom).andE₂

/-- Mapping a Hensel root lift along any `coeffHom` preserves exact root, inverse derivative, and
ideal congruence. -/
theorem hom_preserves_hensel_root (φ : PTm 2) (q F R S q' F' R' S' x M A z K w0 u0 a0 b0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hw0 : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale q F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] packedEval q F R S w0 M A ≐ coeffMul q F R S z a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S w0 M A) u0) ≐ coeffMul q F R S z b0) :
    let W := newtonRoot q F R S M A w0 u0 K
    let U := newtonInv q F R S M A w0 u0 K
    let C := newtonWitC q F R S M A z w0 u0 a0 b0 K
    Γ ⊢[PRAAx] coeffScale q' F' one (inst2 φ W x) ≐ inst2 φ W x ⋏
      coeffScale q' F' one (inst2 φ U x) ≐ inst2 φ U x ⋏
      packedEval q' F' R' S' (inst2 φ W x) M A ≐ coeffZero q' F' ⋏
      coeffMul q' F' R' S' (packedDeriv q' F' R' S' (inst2 φ W x) M A) (inst2 φ U x) ≐
        coeffUnit q' F' R' S' ⋏
      inst2 φ W x ≐ coeffAdd q' F' (inst2 φ w0 x) (coeffMul q' F' R' S' (inst2 φ z x) (inst2 φ C x)) := by
  intro W U C
  have hl := hensel_exact_root q F R S M A z K w0 u0 a0 b0 hq hF hR hz hzK hw0 hu0 hf0 hinv0
  have hWred : Γ ⊢[PRAAx] coeffScale q' F' one (inst2 φ W x) ≐ inst2 φ W x :=
    (coeff_map_scale_one φ q F R S q' F' R' S' x W hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (congrInst2 φ hl.andE₁ (.eqRefl x))
  have hUred : Γ ⊢[PRAAx] coeffScale q' F' one (inst2 φ U x) ≐ inst2 φ U x :=
    (coeff_map_scale_one φ q F R S q' F' R' S' x U hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (congrInst2 φ hl.andE₂.andE₁ (.eqRefl x))
  have hfW' : Γ ⊢[PRAAx] packedEval q' F' R' S' (inst2 φ W x) M A ≐ coeffZero q' F' :=
    (coeff_map_packedEval φ q F R S q' F' R' S' x W M A hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      ((congrInst2 φ hl.andE₂.andE₂.andE₁ (.eqRefl x)).eqTrans hom.andE₁)
  have hDerivU' : Γ ⊢[PRAAx] coeffMul q' F' R' S' (packedDeriv q' F' R' S' (inst2 φ W x) M A)
        (inst2 φ U x) ≐ coeffUnit q' F' R' S' := by
    refine (mul_pair_congr q' F' R' S'
      (coeff_map_packedDeriv φ q F R S q' F' R' S' x W M A hq hF hR hq' hF' hR' hom).eqSymm
      (.eqRefl (inst2 φ U x))).eqTrans ?_
    exact (coeff_map_mul φ q F R S q' F' R' S' x (packedDeriv q F R S W M A) U hom).eqSymm.eqTrans
      ((congrInst2 φ hl.andE₂.andE₂.andE₂.andE₁ (.eqRefl x)).eqTrans hom.andE₂.andE₁)
  have hWc' : Γ ⊢[PRAAx] inst2 φ W x ≐
      coeffAdd q' F' (inst2 φ w0 x) (coeffMul q' F' R' S' (inst2 φ z x) (inst2 φ C x)) :=
    (congrInst2 φ hl.andE₂.andE₂.andE₂.andE₂ (.eqRefl x)).eqTrans
      ((coeff_map_add φ q F R S q' F' R' S' x w0 (coeffMul q F R S z C) hom).eqTrans
        (sum_congr q' F' (.eqRefl (inst2 φ w0 x))
          (coeff_map_mul φ q F R S q' F' R' S' x z C hom)))
  exact .andI hWred (.andI hUred (.andI hfW' (.andI hDerivU' hWc')))

/-- The `coeffHom`-image of a Hensel lift agrees with any Hensel root in the target ring sharing
the mapped base point `(φ(w0), φ(u0))` modulo `(φ(z))`. -/
theorem hom_hensel_root_eq_unique (φ : PTm 2) (q F R S q' F' R' S' x M A z K w0 u0 a0 b0 c2 W' : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hw0 : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale q F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] packedEval q F R S w0 M A ≐ coeffMul q F R S z a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S w0 M A) u0) ≐ coeffMul q F R S z b0)
    (hW'red : Γ ⊢[PRAAx] coeffScale q' F' one W' ≐ W')
    (hfW' : Γ ⊢[PRAAx] packedEval q' F' R' S' W' M A ≐ coeffZero q' F')
    (hW'0 : Γ ⊢[PRAAx] W' ≐ coeffAdd q' F' (inst2 φ w0 x) (coeffMul q' F' R' S' (inst2 φ z x) c2)) :
    Γ ⊢[PRAAx] inst2 φ (newtonRoot q F R S M A w0 u0 K) x ≐ W' := by
  let W := newtonRoot q F R S M A w0 u0 K
  let C := newtonWitC q F R S M A z w0 u0 a0 b0 K
  have hpres := hom_preserves_hensel_root φ q F R S q' F' R' S' x M A z K w0 u0 a0 b0
    hq hF hR hq' hF' hR' hom hz hzK hw0 hu0 hf0 hinv0
  have hz' : Γ ⊢[PRAAx] coeffScale q' F' one (inst2 φ z x) ≐ inst2 φ z x :=
    (coeff_map_scale_one φ q F R S q' F' R' S' x z hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (congrInst2 φ hz (.eqRefl x))
  have hzK' : Γ ⊢[PRAAx] coeffPower q' F' R' S' (inst2 φ z x) K ≐ coeffZero q' F' :=
    (coeff_map_power φ q F R S q' F' R' S' x z K hom).eqSymm.eqTrans
      ((congrInst2 φ hzK (.eqRefl x)).eqTrans hom.andE₁)
  have hw0' : Γ ⊢[PRAAx] coeffScale q' F' one (inst2 φ w0 x) ≐ inst2 φ w0 x :=
    (coeff_map_scale_one φ q F R S q' F' R' S' x w0 hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      (congrInst2 φ hw0 (.eqRefl x))
  have hinv0' : Γ ⊢[PRAAx] coeffSub q' F' (coeffUnit q' F' R' S')
      (coeffMul q' F' R' S' (packedDeriv q' F' R' S' (inst2 φ w0 x) M A) (inst2 φ u0 x)) ≐
      coeffMul q' F' R' S' (inst2 φ z x) (inst2 φ b0 x) := by
    refine (coeffSub_congr q' F' hom.andE₂.andE₁.eqSymm
      (mul_pair_congr q' F' R' S'
        (coeff_map_packedDeriv φ q F R S q' F' R' S' x w0 M A hq hF hR hq' hF' hR' hom).eqSymm
        (.eqRefl (inst2 φ u0 x)))).eqTrans ?_
    refine (coeffSub_congr q' F' (.eqRefl _)
      (coeff_map_mul φ q F R S q' F' R' S' x (packedDeriv q F R S w0 M A) u0 hom).eqSymm).eqTrans ?_
    exact (coeff_map_sub φ q F R S q' F' R' S' x _ _ hq hF hR hq' hF' hR' hom).eqSymm.eqTrans
      ((congrInst2 φ hinv0 (.eqRefl x)).eqTrans
        (coeff_map_mul φ q F R S q' F' R' S' x z b0 hom))
  exact hensel_root_unique q' F' R' S' M A (inst2 φ z x) K (inst2 φ w0 x) (inst2 φ u0 x)
    (inst2 φ b0 x) (inst2 φ C x) c2 (inst2 φ W x) W' hq' hF' hR' hz' hzK' hw0'
    hpres.andE₁ hW'red hpres.andE₂.andE₂.andE₁ hfW' hpres.andE₂.andE₂.andE₂.andE₂ hW'0 hinv0'

end HomFunctoriality

/-! ## Section 2: Geometric Unit Lifting and Finite Nakayama Lemma -/

section GeometricUnitLift

variable [Coefficients]

/-- Every geometric sum `Σ_{i<t} N^i` is coordinate-reduced modulo `q`. -/
theorem geometric_red (q F R S N t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F one (geometric q F R S N t) ≐ geometric q F R S N t := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct t using [subst_coeffScale, subst_geometric]
  · unfold geometric
    ipra_rw [coeff_sum_zero] using [subst_coeffScale]
    exact scalar_zero_vec q F one
  · ipra_step [ih] with [hq, hF, hR, pos] using [subst_coeffScale, subst_geometric, pw]
    ipra_rw [geometric_succ] using [subst_coeffScale]
    exact coeff_scale_one_add _ _ _ _ pos ih (one_fixes_power _ _ _ _ _ _ hq hF hR)

/-- Any `coeffHom` preserves finite geometric sums. -/
theorem coeff_map_geometric (φ : PTm 2) (q F R S q' F' R' S' x N t : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (geometric q F R S N t) x ≐
      geometric q' F' R' S' (inst2 φ N x) t := by
  ipra_induct t using [subst_inst2, subst_geometric]
  · unfold geometric
    refine (congrInst2 φ (coeff_sum_zero geomBody q F (geomArgs q F R S N)) (.eqRefl x)).eqTrans ?_
    exact hom.andE₁.eqTrans (coeff_sum_zero geomBody q' F' (geomArgs q' F' R' S' (inst2 φ N x))).eqSymm
  · ipra_step [ih] with [hom] using [subst_coeffHom, subst_inst2, subst_geometric]
    ipra_scope k sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
      q'1 := q', F'1 := F', R'1 := R', S'1 := S', x1 := x, N1 := N]
    refine (congrInst2 φ (geometric_succ q1 F1 R1 S1 N1 k) (.eqRefl x1)).eqTrans ?_
    refine (coeff_map_add φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 _ _ hom).eqTrans ?_
    exact (sum_congr q'1 F'1 ih
        (coeff_map_power φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 N1 k hom)).eqTrans
      (geometric_succ q'1 F'1 R'1 S'1 (inst2 φ N1 x1) k).eqSymm

variable [ModularCoefficients] [UnitalCoefficients]

/-- When `N^t = 0`, `(1 - N) · geometric N t = 1`. -/
theorem geometric_mul_one_sub (q F R S N t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (nil : Γ ⊢[PRAAx] coeffPower q F R S N t ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffSub q F (coeffUnit q F R S) N) (geometric q F R S N t) ≐
      coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  let G := geometric q F R S N t
  let unit := coeffUnit q F R S
  have hMulSub : Γ ⊢[PRAAx] coeffMul q F R S (coeffSub q F unit N) G ≐
      coeffSub q F G (coeffMul q F R S N G) :=
    (coeff_mul_sub_left q F R S unit N G pos).eqTrans
      (coeffSub_congr q F (coeff_unit_mul_of_red q F R S G hq hF hR (geometric_red q F R S N t hq hF hR))
        (.eqRefl (coeffMul q F R S N G)))
  have hGeom := geometric_inverse q F R S N t pos hF nil
  have hNG : Γ ⊢[PRAAx] coeffScale q F one (coeffMul q F R S N G) ≐ coeffMul q F R S N G :=
    one_product q F R S N G pos
  exact hMulSub.eqTrans ((coeffSub_congr q F hGeom.eqSymm (.eqRefl (coeffMul q F R S N G))).eqTrans
    (coeff_add_sub_cancel_of_red q F unit (coeffMul q F R S N G) pos
      (coeff_unit_one q F R S hq hF hR) hNG))

omit [ModularCoefficients] [UnitalCoefficients] in
/-- Negating a nilpotent element preserves nilpotence at the same exponent. -/
theorem coeff_power_neg_zero (q F R S N t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (nil : Γ ⊢[PRAAx] coeffPower q F R S N t ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffNeg q F N) t ≐ coeffZero q F :=
  (coeff_power_scaled q F R S (pred q) N t hq hF hR).eqTrans
    ((scalar_right_congr q F (pw (pred q) t) nil).eqTrans (scalar_zero_vec q F _))

/-- When `N` is reduced and `N^t = 0`, `(1 + N) · geometric (-N) t = 1`. -/
theorem geometric_mul_one_add (q F R S N t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] coeffScale q F one N ≐ N)
    (nil : Γ ⊢[PRAAx] coeffPower q F R S N t ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffAdd q F (coeffUnit q F R S) N)
        (geometric q F R S (coeffNeg q F N) t) ≐ coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  have hAddSub : Γ ⊢[PRAAx] coeffAdd q F (coeffUnit q F R S) N ≐
      coeffSub q F (coeffUnit q F R S) (coeffNeg q F N) :=
    sum_congr q F (.eqRefl (coeffUnit q F R S)) (coeff_neg_neg_of_red q F N pos hN).eqSymm
  exact (mul_pair_congr q F R S hAddSub (.eqRefl _)).eqTrans
    (geometric_mul_one_sub q F R S (coeffNeg q F N) t hq hF hR
      (coeff_power_neg_zero q F R S N t hq hF hR nil))

/-- Finite Nakayama lemma (multiplicative form): if `h` is reduced, `N^K = 0`, and `(1 - N) · h = 0`,
then `h = 0`. -/
theorem nakayama_zero_of_mul_sub (q F R S N K h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hh : Γ ⊢[PRAAx] coeffScale q F one h ≐ h)
    (nil : Γ ⊢[PRAAx] coeffPower q F R S N K ≐ coeffZero q F)
    (hmul : Γ ⊢[PRAAx] coeffMul q F R S (coeffSub q F (coeffUnit q F R S) N) h ≐ coeffZero q F) :
    Γ ⊢[PRAAx] h ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  let G := geometric q F R S N K
  have hInv := geometric_mul_one_sub q F R S N K hq hF hR nil
  refine (coeff_unit_mul_of_red q F R S h hq hF hR hh).eqSymm.eqTrans ?_
  refine (mul_pair_congr q F R S hInv.eqSymm (.eqRefl h)).eqTrans ?_
  refine (coeff_mul_assoc q F R S (coeffSub q F (coeffUnit q F R S) N) G h hq hF hR).eqTrans ?_
  refine (mul_pair_congr q F R S (.eqRefl _) (coeff_mul_comm q F R S G h pos hF)).eqTrans ?_
  refine (coeff_mul_assoc q F R S (coeffSub q F (coeffUnit q F R S) N) h G hq hF hR).eqSymm.eqTrans ?_
  exact (mul_pair_congr q F R S hmul (.eqRefl G)).eqTrans (empty_left_product q F R S G)

/-- Finite Nakayama lemma (fixed-point form): if `h` is reduced, `N^K = 0`, and `h = N · h`, then
`h = 0`. -/
theorem nakayama_zero_of_fixed (q F R S N K h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hh : Γ ⊢[PRAAx] coeffScale q F one h ≐ h)
    (nil : Γ ⊢[PRAAx] coeffPower q F R S N K ≐ coeffZero q F)
    (hfix : Γ ⊢[PRAAx] h ≐ coeffMul q F R S N h) :
    Γ ⊢[PRAAx] h ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  have hmul : Γ ⊢[PRAAx] coeffMul q F R S (coeffSub q F (coeffUnit q F R S) N) h ≐ coeffZero q F :=
    (coeff_mul_sub_left q F R S (coeffUnit q F R S) N h pos).eqTrans
      ((coeffSub_congr q F (coeff_unit_mul_of_red q F R S h hq hF hR hh) hfix.eqSymm).eqTrans
        (coeff_sub_self_of_red q F h pos hh))
  exact nakayama_zero_of_mul_sub q F R S N K h hq hF hR hh nil hmul

/-- Lifts any approximate inverse `u0` satisfying `1 - A · u0 = z · d` (with `z^K = 0`) to a reduced
exact inverse `u := u0 · geometric (z · d) K` with `A · u = 1`. -/
theorem unit_lift_of_nilpotent_defect (q F R S z K A u0 d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hdef : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (coeffMul q F R S A u0) ≐
      coeffMul q F R S z d) :
    let u := coeffMul q F R S u0 (geometric q F R S (coeffMul q F R S z d) K)
    Γ ⊢[PRAAx] coeffScale q F one u ≐ u ⋏ coeffMul q F R S A u ≐ coeffUnit q F R S := by
  intro u
  have pos := le_trans Common.one_le_two hq
  let zd := coeffMul q F R S z d
  let G := geometric q F R S zd K
  have hu_red : Γ ⊢[PRAAx] coeffScale q F one u ≐ u := one_product q F R S u0 G pos
  have hzdK : Γ ⊢[PRAAx] coeffPower q F R S zd K ≐ coeffZero q F :=
    (coeff_power_product q F R S z d K hq hF hR).eqTrans
      ((mul_pair_congr q F R S hzK (.eqRefl _)).eqTrans (empty_left_product q F R S _))
  have hAu0 : Γ ⊢[PRAAx] coeffMul q F R S A u0 ≐ coeffSub q F (coeffUnit q F R S) zd := by
    have hunitRed := coeff_unit_one q F R S hq hF hR
    have hAu0Red := one_product q F R S A u0 pos
    have hSubSub : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
        (coeffSub q F (coeffUnit q F R S) (coeffMul q F R S A u0)) ≐ coeffMul q F R S A u0 :=
      (sum_congr q F (.eqRefl _) (coeff_neg_add q F (coeffUnit q F R S)
          (coeffNeg q F (coeffMul q F R S A u0)) pos)).eqTrans
        ((add_assoc_vec q F (coeffUnit q F R S) (coeffNeg q F (coeffUnit q F R S))
            (coeffNeg q F (coeffNeg q F (coeffMul q F R S A u0))) pos).eqSymm.eqTrans
          ((sum_congr q F (coeff_add_neg_of_red q F (coeffUnit q F R S) pos hunitRed)
              (coeff_neg_neg_of_red q F (coeffMul q F R S A u0) pos hAu0Red)).eqTrans
            (coeff_zero_add_of_red q F (coeffMul q F R S A u0) pos hAu0Red)))
    exact hSubSub.eqSymm.eqTrans (coeffSub_congr q F (.eqRefl (coeffUnit q F R S)) hdef)
  have hProd : Γ ⊢[PRAAx] coeffMul q F R S A u ≐ coeffUnit q F R S :=
    (coeff_mul_assoc q F R S A u0 G hq hF hR).eqSymm.eqTrans
      ((mul_pair_congr q F R S hAu0 (.eqRefl G)).eqTrans
        (geometric_mul_one_sub q F R S zd K hq hF hR hzdK))
  exact .andI hu_red hProd

/-- Lifts any approximate inverse `u0` satisfying `A · u0 = 1 + z · d` (with `z^K = 0`) to a reduced
exact inverse `u := u0 · geometric (-(z · d)) K` with `A · u = 1`. -/
theorem unit_lift_of_add_defect (q F R S z K A u0 d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hdef : Γ ⊢[PRAAx] coeffMul q F R S A u0 ≐ coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S z d)) :
    let u := coeffMul q F R S u0 (geometric q F R S (coeffNeg q F (coeffMul q F R S z d)) K)
    Γ ⊢[PRAAx] coeffScale q F one u ≐ u ⋏ coeffMul q F R S A u ≐ coeffUnit q F R S := by
  intro u
  have pos := le_trans Common.one_le_two hq
  let zd := coeffMul q F R S z d
  let G := geometric q F R S (coeffNeg q F zd) K
  have hzdRed : Γ ⊢[PRAAx] coeffScale q F one zd ≐ zd := one_product q F R S z d pos
  have hzdK : Γ ⊢[PRAAx] coeffPower q F R S zd K ≐ coeffZero q F :=
    (coeff_power_product q F R S z d K hq hF hR).eqTrans
      ((mul_pair_congr q F R S hzK (.eqRefl _)).eqTrans (empty_left_product q F R S _))
  have hProd : Γ ⊢[PRAAx] coeffMul q F R S A u ≐ coeffUnit q F R S :=
    (coeff_mul_assoc q F R S A u0 G hq hF hR).eqSymm.eqTrans
      ((mul_pair_congr q F R S hdef (.eqRefl G)).eqTrans
        (geometric_mul_one_add q F R S zd K hq hF hR hzdRed hzdK))
  exact .andI (one_product q F R S u0 G pos) hProd

end GeometricUnitLift

/-! ## Section 3: Exact `d`-th Root Newton/Hensel Lifting (`W^d = C`) -/

section NthRootHensel

variable [Coefficients]

private theorem coeff_add_sub_assoc (q F A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffSub q F (coeffAdd q F A B) C ≐ coeffAdd q F (coeffSub q F A C) B :=
  (add_assoc_vec q F A B (coeffNeg q F C) hq).eqTrans
    ((sum_congr q F (.eqRefl A) (add_comm_vec q F B (coeffNeg q F C))).eqTrans
      (add_assoc_vec q F A (coeffNeg q F C) B hq).eqSymm)

/-- Second-order Taylor expansion for `(w + h)^d - C` (`d ≥ 1`). -/
theorem power_sub_taylor [ModularCoefficients] (q F R S w h C d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S (coeffAdd q F w h) d) C ≐
      coeffAdd q F
        (coeffAdd q F (coeffSub q F (coeffPower q F R S w d) C)
          (coeffMul q F R S (coeffScale q F d (coeffPower q F R S w (pred d))) h))
        (coeffMul q F R S (coeffMul q F R S h h) (powerTaylorQuot q F R S w h d)) := by
  have pos := le_trans Common.one_le_two hq
  have hd_succ : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le hd
  have hpred : Γ ⊢[PRAAx] pred (succ (pred d)) ≐ pred d := pred_succ (pred d)
  have ht0 := (coeff_power_congr q F R S (.eqRefl (coeffAdd q F w h)) hd_succ).eqTrans
    (coeff_power_taylor q F R S w h (succ (pred d)) hq hF hR)
  have hwd_back : Γ ⊢[PRAAx] coeffPower q F R S w (succ (pred d)) ≐ coeffPower q F R S w d :=
    coeff_power_congr q F R S (.eqRefl w) hd_succ.eqSymm
  have hdf_back : Γ ⊢[PRAAx] coeffScale q F (succ (pred d)) (coeffPower q F R S w (pred (succ (pred d)))) ≐
      coeffScale q F d (coeffPower q F R S w (pred d)) :=
    (coeff_scale_congr_scalar q F _ hd_succ.eqSymm).eqTrans
      (scalar_right_congr q F d (coeff_power_congr q F R S (.eqRefl w) hpred))
  have hQ_back : Γ ⊢[PRAAx] powerTaylorQuot q F R S w h (succ (pred d)) ≐
      powerTaylorQuot q F R S w h d := by
    have heq := hd_succ.eqSymm
    ipra_rw [heq] using [subst_powerTaylorQuot]
  have ht : Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F w h) d ≐
      coeffAdd q F
        (coeffAdd q F (coeffPower q F R S w d)
          (coeffMul q F R S (coeffScale q F d (coeffPower q F R S w (pred d))) h))
        (coeffMul q F R S (coeffMul q F R S h h) (powerTaylorQuot q F R S w h d)) :=
    ht0.eqTrans (sum_congr q F (sum_congr q F hwd_back (mul_pair_congr q F R S hdf_back (.eqRefl h)))
      (mul_pair_congr q F R S (.eqRefl (coeffMul q F R S h h)) hQ_back))
  exact (coeffSub_congr q F ht (.eqRefl C)).eqTrans
    ((coeff_add_sub_assoc q F _ _ C pos).eqTrans
      (sum_congr q F (coeff_add_sub_assoc q F _ _ C pos) (.eqRefl _)))

/-- First-order increment expansion for `d • (w + h)^{d - 1}`. -/
theorem power_deriv_add_first (q F R S w h d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F d (coeffPower q F R S (coeffAdd q F w h) (pred d)) ≐
      coeffAdd q F (coeffScale q F d (coeffPower q F R S w (pred d)))
        (coeffMul q F R S h (coeffScale q F d (powerFirstQuot q F R S w h (pred d)))) := by
  have pos := le_trans Common.one_le_two hq
  exact (scalar_right_congr q F d (coeff_power_add_first q F R S w h (pred d) hq hF hR)).eqTrans
    ((scalar_sum_vec q F d _ _ pos).eqTrans
      (sum_congr q F (.eqRefl _) (coeff_scalar_right q F R S d h _ pos hF).eqSymm))

/-- One Newton root update step for `w^d - C`. -/
def nthRootNextW (q F R S C d w u : PTm n) :=
  coeffSub q F w (coeffMul q F R S u (coeffSub q F (coeffPower q F R S w d) C))
omit [Coefficients] in
ipra_subst nthRootNextW [subst_coeffSub, subst_coeffMul, subst_coeffPower]

/-- One Schultz inverse update step for `d • w^{d - 1}`. -/
def nthRootNextU (q F R S C d w u : PTm n) :=
  let w' := nthRootNextW q F R S C d w u
  coeffMul q F R S u (coeffSub q F (coeffScale q F two (coeffUnit q F R S))
    (coeffMul q F R S (coeffScale q F d (coeffPower q F R S w' (pred d))) u))
omit [Coefficients] in
ipra_subst nthRootNextU [subst_nthRootNextW, subst_coeffMul, subst_coeffSub, subst_coeffScale,
  subst_coeffUnit, subst_coeffPower]

private def nthRootStart : PTm 1 := sndT (var 0)

private def nthRootData (q F R S C d : PTm n) := pairT (pairT (pairT q F) (pairT R S)) (pairT C d)
omit [Coefficients] in
ipra_subst nthRootData

private def nthRootParam (q F R S C d w0 u0 : PTm n) := pairT (nthRootData q F R S C d) (pairT w0 u0)
omit [Coefficients] in
ipra_subst nthRootParam [subst_nthRootData]

private def nthRootStep : PTm 3 :=
  let dat := fstT (var 2)
  let qF := fstT (fstT dat); let rs := sndT (fstT dat); let cd := sndT dat
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  let C := fstT cd; let d := sndT cd
  pairT (nthRootNextW q F R S C d (fstT (var 1)) (sndT (var 1)))
    (nthRootNextU q F R S C d (fstT (var 1)) (sndT (var 1)))

private def nthRootPair (q F R S C d w0 u0 s : PTm n) :=
  ap2 (rec2 nthRootStart nthRootStep) s (nthRootParam q F R S C d w0 u0)
omit [Coefficients] in
ipra_subst nthRootPair [subst_ap2, subst_nthRootParam]

/-- `s`-th Newton root iterate for `w^d = C`. -/
def nthRootIter (q F R S C d w0 u0 s : PTm n) := fstT (nthRootPair q F R S C d w0 u0 s)
omit [Coefficients] in
ipra_subst nthRootIter [subst_nthRootPair]

/-- `s`-th Schultz inverse iterate for `d • w^{d - 1}`. -/
def nthRootInvIter (q F R S C d w0 u0 s : PTm n) := sndT (nthRootPair q F R S C d w0 u0 s)
omit [Coefficients] in
ipra_subst nthRootInvIter [subst_nthRootPair]

private theorem nthRootPair_zero (q F R S C d w0 u0 : PTm n) :
    Γ ⊢[PRAAx] nthRootPair q F R S C d w0 u0 zero ≐ pairT w0 u0 := by
  refine (rec2_zero nthRootStart nthRootStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 nthRootStart (nthRootParam q F R S C d w0 u0) ≐ pairT w0 u0
  ipra_eval [inst1, nthRootStart, nthRootParam, subst_nthRootData]

private theorem nthRootPair_succ (q F R S C d w0 u0 s : PTm n) :
    Γ ⊢[PRAAx] nthRootPair q F R S C d w0 u0 (succ s) ≐
      pairT (nthRootNextW q F R S C d (nthRootIter q F R S C d w0 u0 s) (nthRootInvIter q F R S C d w0 u0 s))
        (nthRootNextU q F R S C d (nthRootIter q F R S C d w0 u0 s) (nthRootInvIter q F R S C d w0 u0 s)) := by
  refine (rec2_succ nthRootStart nthRootStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 nthRootStep s (nthRootPair q F R S C d w0 u0 s)
    (nthRootParam q F R S C d w0 u0) ≐ _
  ipra_eval [nthRootStep, nthRootParam, nthRootData, nthRootIter, nthRootInvIter,
    subst_nthRootNextW, subst_nthRootNextU]

theorem nthRootIter_zero (q F R S C d w0 u0 : PTm n) :
    Γ ⊢[PRAAx] nthRootIter q F R S C d w0 u0 zero ≐ w0 :=
  (congrFst (nthRootPair_zero q F R S C d w0 u0)).eqTrans (fst_pair _ _)

theorem nthRootInvIter_zero (q F R S C d w0 u0 : PTm n) :
    Γ ⊢[PRAAx] nthRootInvIter q F R S C d w0 u0 zero ≐ u0 :=
  (congrSnd (nthRootPair_zero q F R S C d w0 u0)).eqTrans (snd_pair _ _)

theorem nthRootIter_succ (q F R S C d w0 u0 s : PTm n) :
    Γ ⊢[PRAAx] nthRootIter q F R S C d w0 u0 (succ s) ≐
      nthRootNextW q F R S C d (nthRootIter q F R S C d w0 u0 s) (nthRootInvIter q F R S C d w0 u0 s) :=
  (congrFst (nthRootPair_succ q F R S C d w0 u0 s)).eqTrans (fst_pair _ _)

theorem nthRootInvIter_succ (q F R S C d w0 u0 s : PTm n) :
    Γ ⊢[PRAAx] nthRootInvIter q F R S C d w0 u0 (succ s) ≐
      nthRootNextU q F R S C d (nthRootIter q F R S C d w0 u0 s) (nthRootInvIter q F R S C d w0 u0 s) :=
  (congrSnd (nthRootPair_succ q F R S C d w0 u0 s)).eqTrans (snd_pair _ _)

/-- Exact single-step quadratic convergence for `w^d - C` and inverse defect
`1 - (d • w^{d - 1}) · u`. -/
theorem nth_root_step_quadratic [ModularCoefficients] [UnitalCoefficients] (q F R S C d w u z a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] coeffScale q F one w ≐ w)
    (hf : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S w d) C ≐ coeffMul q F R S z a)
    (hinv : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (coeffScale q F d (coeffPower q F R S w (pred d))) u) ≐
        coeffMul q F R S z b) :
    let w' := nthRootNextW q F R S C d w u
    let u' := nthRootNextU q F R S C d w u
    let fw := coeffSub q F (coeffPower q F R S w d) C
    let h := coeffNeg q F (coeffMul q F R S u fw)
    let Q := powerTaylorQuot q F R S w h d
    let D := coeffScale q F d (powerFirstQuot q F R S w h (pred d))
    let mul := coeffMul q F R S
    let e := coeffAdd q F b (mul (mul u a) (mul D u))
    Γ ⊢[PRAAx] coeffScale q F one w' ≐ w' ⋏
      coeffScale q F one u' ≐ u' ⋏
      w' ≐ coeffAdd q F w (mul z (coeffNeg q F (mul u a))) ⋏
      coeffSub q F (coeffPower q F R S w' d) C ≐
        mul (mul z z) (coeffAdd q F (mul b a) (mul (mul (mul u a) (mul u a)) Q)) ⋏
      coeffSub q F (coeffUnit q F R S) (mul (coeffScale q F d (coeffPower q F R S w' (pred d))) u') ≐
        mul (mul z z) (mul e e) := by
  intro w' u' fw h Q D mul e
  have pos := le_trans Common.one_le_two hq
  have hunitRed : Γ ⊢[PRAAx] coeffScale q F one (coeffUnit q F R S) ≐ coeffUnit q F R S :=
    coeff_unit_one q F R S hq hF hR
  have hwRed : Γ ⊢[PRAAx] coeffScale q F one w' ≐ w' := coeff_sub_red q F w _ pos hw
  have huRed : Γ ⊢[PRAAx] coeffScale q F one u' ≐ u' := one_product q F R S _ _ pos
  have hStepW : Γ ⊢[PRAAx] w' ≐ coeffAdd q F w (mul z (coeffNeg q F (mul u a))) := by
    have p1 : Γ ⊢[PRAAx] mul u fw ≐ mul z (mul u a) :=
      (mul_pair_congr q F R S (.eqRefl u) hf).eqTrans (coeff_mul_assoc_swap12 q F R S u z a hq hF hR)
    have p2 : Γ ⊢[PRAAx] h ≐ mul z (coeffNeg q F (mul u a)) :=
      (coeffNeg_congr q F p1).eqTrans (coeff_mul_neg_right q F R S z (mul u a) pos hF).eqSymm
    exact sum_congr q F (.eqRefl w) p2
  have hh_sq : Γ ⊢[PRAAx] mul h h ≐ mul (mul z z) (mul (mul u a) (mul u a)) := by
    have p1 : Γ ⊢[PRAAx] mul (coeffNeg q F (mul u fw)) (coeffNeg q F (mul u fw)) ≐
        mul (mul u fw) (mul u fw) :=
      (coeff_mul_neg_left q F R S _ _ pos).eqTrans
        ((coeffNeg_congr q F (coeff_mul_neg_right q F R S _ _ pos hF)).eqTrans
          (coeff_neg_neg_of_red q F (mul (mul u fw) (mul u fw)) pos (one_product q F R S _ _ pos)))
    have hufw : Γ ⊢[PRAAx] mul u fw ≐ mul z (mul u a) :=
      (mul_pair_congr q F R S (.eqRefl u) hf).eqTrans (coeff_mul_assoc_swap12 q F R S u z a hq hF hR)
    exact p1.eqTrans ((mul_pair_congr q F R S hufw hufw).eqTrans
      (coeff_mul_pair_swap q F R S z (mul u a) z (mul u a) hq hF hR))
  have hEvalW' : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S w' d) C ≐
      mul (mul z z) (coeffAdd q F (mul b a) (mul (mul (mul u a) (mul u a)) Q)) := by
    have hTay := power_sub_taylor q F R S w h C d hq hF hR hd
    have hfwRed : Γ ⊢[PRAAx] coeffScale q F one fw ≐ fw :=
      coeff_sub_red q F (coeffPower q F R S w d) C pos (one_fixes_power q F R S w d hq hF hR)
    let df := coeffScale q F d (coeffPower q F R S w (pred d))
    have hlin : Γ ⊢[PRAAx] coeffAdd q F fw (mul df h) ≐ mul (mul z z) (mul b a) := by
      have pA : Γ ⊢[PRAAx] coeffAdd q F fw (mul df h) ≐
          coeffSub q F (mul (coeffUnit q F R S) fw) (mul (mul df u) fw) := by
        refine sum_congr q F (coeff_unit_mul_of_red q F R S fw hq hF hR hfwRed).eqSymm ?_
        exact (coeff_mul_neg_right q F R S df (mul u fw) pos hF).eqTrans
          (coeffNeg_congr q F (coeff_mul_assoc q F R S df u fw hq hF hR).eqSymm)
      have pB := coeff_mul_sub_left q F R S (coeffUnit q F R S) (mul df u) fw pos
      exact pA.eqTrans (pB.eqSymm.eqTrans
        ((mul_pair_congr q F R S hinv hf).eqTrans (coeff_mul_pair_swap q F R S z b z a hq hF hR)))
    have hquad : Γ ⊢[PRAAx] mul (mul h h) Q ≐ mul (mul z z) (mul (mul (mul u a) (mul u a)) Q) :=
      (mul_pair_congr q F R S hh_sq (.eqRefl Q)).eqTrans
        (coeff_mul_assoc q F R S (mul z z) (mul (mul u a) (mul u a)) Q hq hF hR)
    exact (hTay.eqTrans (sum_congr q F hlin hquad)).eqTrans
      (mul_add_vec q F R S (mul z z) (mul b a) (mul (mul (mul u a) (mul u a)) Q) pos).eqSymm
  have hInvW' : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (mul (coeffScale q F d (coeffPower q F R S w' (pred d))) u') ≐ mul (mul z z) (mul e e) := by
    let df := coeffScale q F d (coeffPower q F R S w (pred d))
    let df' := coeffScale q F d (coeffPower q F R S w' (pred d))
    let x := mul df' u
    let r' := coeffSub q F (coeffUnit q F R S) x
    have hr'Red : Γ ⊢[PRAAx] coeffScale q F one r' ≐ r' := coeff_sub_red q F _ _ pos hunitRed
    have hxRed : Γ ⊢[PRAAx] coeffScale q F one x ≐ x := one_product q F R S _ _ pos
    have hDerivExp : Γ ⊢[PRAAx] x ≐ coeffAdd q F (mul df u) (mul h (mul D u)) :=
      (mul_pair_congr q F R S (power_deriv_add_first q F R S w h d hq hF hR) (.eqRefl u)).eqTrans
        ((add_mul_vec q F R S df (mul h D) u pos).eqTrans
          (sum_congr q F (.eqRefl _) (coeff_mul_assoc q F R S h D u hq hF hR)))
    have hNegTerm : Γ ⊢[PRAAx] coeffNeg q F (mul h (mul D u)) ≐
        mul z (mul (mul u a) (mul D u)) := by
      have p1 : Γ ⊢[PRAAx] mul u fw ≐ mul z (mul u a) :=
        (mul_pair_congr q F R S (.eqRefl u) hf).eqTrans (coeff_mul_assoc_swap12 q F R S u z a hq hF hR)
      have p2 : Γ ⊢[PRAAx] coeffNeg q F (mul h (mul D u)) ≐ mul (mul u fw) (mul D u) :=
        (coeffNeg_congr q F (coeff_mul_neg_left q F R S (mul u fw) (mul D u) pos)).eqTrans
          (coeff_neg_neg_of_red q F _ pos (one_product q F R S _ _ pos))
      exact p2.eqTrans ((mul_pair_congr q F R S p1 (.eqRefl _)).eqTrans
        (coeff_mul_assoc q F R S z (mul u a) (mul D u) hq hF hR))
    have hr'_eq : Γ ⊢[PRAAx] r' ≐ mul z e := by
      refine (coeffSub_congr q F (.eqRefl _) hDerivExp).eqTrans ?_
      refine (sum_congr q F (.eqRefl _) (coeff_neg_add q F _ _ pos)).eqTrans ?_
      refine (add_assoc_vec q F (coeffUnit q F R S) _ _ pos).eqSymm.eqTrans ?_
      exact (sum_congr q F hinv hNegTerm).eqTrans (mul_add_vec q F R S z b (mul (mul u a) (mul D u)) pos).eqSymm
    have htwoSub : Γ ⊢[PRAAx] coeffSub q F (coeffScale q F two (coeffUnit q F R S)) x ≐
        coeffAdd q F (coeffUnit q F R S) r' :=
      (sum_congr q F (coeff_scale_two_of_red q F (coeffUnit q F R S) pos hunitRed) (.eqRefl _)).eqTrans
        (add_assoc_vec q F (coeffUnit q F R S) (coeffUnit q F R S) (coeffNeg q F x) pos)
    have hx_add_r : Γ ⊢[PRAAx] coeffAdd q F x r' ≐ coeffUnit q F R S :=
      (add_comm_vec q F x r').eqTrans (coeff_sub_add_cancel_of_red q F (coeffUnit q F R S) x pos hunitRed hxRed)
    have hProdId : Γ ⊢[PRAAx] coeffAdd q F (mul df' u') (mul r' r') ≐ coeffUnit q F R S := by
      have hu'Eq : Γ ⊢[PRAAx] mul df' u' ≐ mul x (coeffAdd q F (coeffUnit q F R S) r') :=
        (coeff_mul_assoc q F R S df' u _ hq hF hR).eqSymm.eqTrans
          (mul_pair_congr q F R S (.eqRefl x) htwoSub)
      have hMulSum : Γ ⊢[PRAAx] mul x (coeffAdd q F (coeffUnit q F R S) r') ≐ coeffAdd q F x (mul x r') :=
        (mul_add_vec q F R S x (coeffUnit q F R S) r' pos).eqTrans
          (sum_congr q F (coeff_mul_unit_of_red q F R S x hq hF hR hxRed) (.eqRefl _))
      refine (sum_congr q F (hu'Eq.eqTrans hMulSum) (.eqRefl _)).eqTrans ?_
      refine (add_assoc_vec q F x (mul x r') (mul r' r') pos).eqTrans ?_
      refine (sum_congr q F (.eqRefl _) ?_).eqTrans hx_add_r
      exact (add_mul_vec q F R S x r' r' pos).eqSymm.eqTrans
        ((mul_pair_congr q F R S hx_add_r (.eqRefl _)).eqTrans (coeff_unit_mul_of_red q F R S r' hq hF hR hr'Red))
    have hSubEq : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (mul df' u') ≐ mul r' r' :=
      (coeffSub_congr q F hProdId.eqSymm (.eqRefl _)).eqTrans
        ((sum_congr q F (add_comm_vec q F (mul df' u') (mul r' r')) (.eqRefl _)).eqTrans
          (coeff_add_sub_cancel_of_red q F (mul r' r') (mul df' u') pos
            (one_product q F R S r' r' pos) (one_product q F R S df' u' pos)))
    exact hSubEq.eqTrans ((mul_pair_congr q F R S hr'_eq hr'_eq).eqTrans
      (coeff_mul_pair_swap q F R S z e z e hq hF hR))
  exact .andI hwRed (.andI huRed (.andI hStepW (.andI hEvalW' hInvW')))

private def nrCertStart : PTm 1 :=
  let s := sndT (var 0)
  let ab := sndT (fstT s)
  pairT (fstT ab) (pairT (sndT ab) (sndT s))

private def nrCertData (q F R S C d z w0 u0 a0 b0 : PTm n) :=
  pairT (nthRootParam q F R S C d w0 u0)
    (pairT (pairT z (pairT a0 b0)) (pairT (coeffZero q F) (coeffUnit q F R S)))
omit [Coefficients] in
ipra_subst nrCertData [subst_nthRootParam, subst_coeffZero, subst_coeffUnit]

private def nrCertStep : PTm 3 :=
  let param := fstT (var 2)
  let dat := fstT param
  let qF := fstT (fstT dat); let rs := sndT (fstT dat); let cd := sndT dat
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  let C := fstT cd; let d := sndT cd
  let wu0 := sndT param
  let w0 := fstT wu0; let u0 := sndT wu0
  let z := fstT (fstT (sndT (var 2)))
  let ws := nthRootIter q F R S C d w0 u0 (var 0)
  let us := nthRootInvIter q F R S C d w0 u0 (var 0)
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := fstT (sndT (sndT (var 1)))
  let zp := sndT (sndT (sndT (var 1)))
  let fw := coeffSub q F (coeffPower q F R S ws d) C
  let h := coeffNeg q F (coeffMul q F R S us fw)
  let Q := powerTaylorQuot q F R S ws h d
  let D := coeffScale q F d (powerFirstQuot q F R S ws h (pred d))
  let mul := coeffMul q F R S
  let a' := coeffAdd q F (mul b a) (mul (mul (mul us a) (mul us a)) Q)
  let e := coeffAdd q F b (mul (mul us a) (mul D us))
  let b' := mul e e
  let c' := coeffAdd q F c (mul zp (coeffNeg q F (mul us a)))
  let zp' := mul zp (mul z zp)
  pairT a' (pairT b' (pairT c' zp'))

private def nrCert (q F R S C d z w0 u0 a0 b0 s : PTm n) :=
  ap2 (rec2 nrCertStart nrCertStep) s (nrCertData q F R S C d z w0 u0 a0 b0)
omit [Coefficients] in
ipra_subst nrCert [subst_ap2, subst_nrCertData]

def nthRootWitA (q F R S C d z w0 u0 a0 b0 s : PTm n) :=
  fstT (nrCert q F R S C d z w0 u0 a0 b0 s)
omit [Coefficients] in
ipra_subst nthRootWitA [subst_nrCert]

def nthRootWitB (q F R S C d z w0 u0 a0 b0 s : PTm n) :=
  fstT (sndT (nrCert q F R S C d z w0 u0 a0 b0 s))
omit [Coefficients] in
ipra_subst nthRootWitB [subst_nrCert]

def nthRootWitC (q F R S C d z w0 u0 a0 b0 s : PTm n) :=
  fstT (sndT (sndT (nrCert q F R S C d z w0 u0 a0 b0 s)))
omit [Coefficients] in
ipra_subst nthRootWitC [subst_nrCert]

def nthRootWitZp (q F R S C d z w0 u0 a0 b0 s : PTm n) :=
  sndT (sndT (sndT (nrCert q F R S C d z w0 u0 a0 b0 s)))
omit [Coefficients] in
ipra_subst nthRootWitZp [subst_nrCert]

private theorem nrCert_zero (q F R S C d z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] nrCert q F R S C d z w0 u0 a0 b0 zero ≐
      pairT a0 (pairT b0 (pairT (coeffZero q F) (coeffUnit q F R S))) := by
  refine (rec2_zero nrCertStart nrCertStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 nrCertStart (nrCertData q F R S C d z w0 u0 a0 b0) ≐ _
  ipra_eval [inst1, nrCertStart, nrCertData, subst_nthRootParam, subst_coeffZero, subst_coeffUnit]

private theorem nrCert_succ (q F R S C d z w0 u0 a0 b0 s : PTm n) :
    let ws := nthRootIter q F R S C d w0 u0 s
    let us := nthRootInvIter q F R S C d w0 u0 s
    let a := nthRootWitA q F R S C d z w0 u0 a0 b0 s
    let b := nthRootWitB q F R S C d z w0 u0 a0 b0 s
    let c := nthRootWitC q F R S C d z w0 u0 a0 b0 s
    let zp := nthRootWitZp q F R S C d z w0 u0 a0 b0 s
    let fw := coeffSub q F (coeffPower q F R S ws d) C
    let h := coeffNeg q F (coeffMul q F R S us fw)
    let Q := powerTaylorQuot q F R S ws h d
    let D := coeffScale q F d (powerFirstQuot q F R S ws h (pred d))
    let mul := coeffMul q F R S
    let a' := coeffAdd q F (mul b a) (mul (mul (mul us a) (mul us a)) Q)
    let e := coeffAdd q F b (mul (mul us a) (mul D us))
    let b' := mul e e
    let c' := coeffAdd q F c (mul zp (coeffNeg q F (mul us a)))
    let zp' := mul zp (mul z zp)
    Γ ⊢[PRAAx] nrCert q F R S C d z w0 u0 a0 b0 (succ s) ≐
      pairT a' (pairT b' (pairT c' zp')) := by
  refine (rec2_succ nrCertStart nrCertStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 nrCertStep s (nrCert q F R S C d z w0 u0 a0 b0 s)
    (nrCertData q F R S C d z w0 u0 a0 b0) ≐ _
  ipra_eval [nrCertStep, nrCertData, nthRootParam, nthRootData, nthRootWitA, nthRootWitB,
    nthRootWitC, nthRootWitZp, subst_nthRootIter, subst_nthRootInvIter, subst_coeffSub,
    subst_coeffPower, subst_coeffNeg, subst_coeffMul, subst_powerTaylorQuot, subst_coeffScale,
    subst_powerFirstQuot, subst_coeffAdd]

theorem nthRootWitA_zero (q F R S C d z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] nthRootWitA q F R S C d z w0 u0 a0 b0 zero ≐ a0 :=
  (congrFst (nrCert_zero q F R S C d z w0 u0 a0 b0)).eqTrans (fst_pair _ _)

theorem nthRootWitB_zero (q F R S C d z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] nthRootWitB q F R S C d z w0 u0 a0 b0 zero ≐ b0 :=
  (congrFst (congrSnd (nrCert_zero q F R S C d z w0 u0 a0 b0))).eqTrans
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

theorem nthRootWitC_zero (q F R S C d z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] nthRootWitC q F R S C d z w0 u0 a0 b0 zero ≐ coeffZero q F :=
  (congrFst (congrSnd (congrSnd (nrCert_zero q F R S C d z w0 u0 a0 b0)))).eqTrans
    ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))

theorem nthRootWitZp_zero (q F R S C d z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] nthRootWitZp q F R S C d z w0 u0 a0 b0 zero ≐ coeffUnit q F R S :=
  (congrSnd (congrSnd (congrSnd (nrCert_zero q F R S C d z w0 u0 a0 b0)))).eqTrans
    ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))

theorem nthRootWitA_succ (q F R S C d z w0 u0 a0 b0 s : PTm n) :
    let ws := nthRootIter q F R S C d w0 u0 s
    let us := nthRootInvIter q F R S C d w0 u0 s
    let a := nthRootWitA q F R S C d z w0 u0 a0 b0 s
    let b := nthRootWitB q F R S C d z w0 u0 a0 b0 s
    let h := coeffNeg q F (coeffMul q F R S us (coeffSub q F (coeffPower q F R S ws d) C))
    let Q := powerTaylorQuot q F R S ws h d
    Γ ⊢[PRAAx] nthRootWitA q F R S C d z w0 u0 a0 b0 (succ s) ≐
      coeffAdd q F (coeffMul q F R S b a)
        (coeffMul q F R S (coeffMul q F R S (coeffMul q F R S us a) (coeffMul q F R S us a)) Q) :=
  (congrFst (nrCert_succ q F R S C d z w0 u0 a0 b0 s)).eqTrans (fst_pair _ _)

theorem nthRootWitB_succ (q F R S C d z w0 u0 a0 b0 s : PTm n) :
    let ws := nthRootIter q F R S C d w0 u0 s
    let us := nthRootInvIter q F R S C d w0 u0 s
    let a := nthRootWitA q F R S C d z w0 u0 a0 b0 s
    let b := nthRootWitB q F R S C d z w0 u0 a0 b0 s
    let h := coeffNeg q F (coeffMul q F R S us (coeffSub q F (coeffPower q F R S ws d) C))
    let D := coeffScale q F d (powerFirstQuot q F R S ws h (pred d))
    let e := coeffAdd q F b (coeffMul q F R S (coeffMul q F R S us a) (coeffMul q F R S D us))
    Γ ⊢[PRAAx] nthRootWitB q F R S C d z w0 u0 a0 b0 (succ s) ≐ coeffMul q F R S e e :=
  (congrFst (congrSnd (nrCert_succ q F R S C d z w0 u0 a0 b0 s))).eqTrans
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

theorem nthRootWitC_succ (q F R S C d z w0 u0 a0 b0 s : PTm n) :
    let us := nthRootInvIter q F R S C d w0 u0 s
    let a := nthRootWitA q F R S C d z w0 u0 a0 b0 s
    let c := nthRootWitC q F R S C d z w0 u0 a0 b0 s
    let zp := nthRootWitZp q F R S C d z w0 u0 a0 b0 s
    Γ ⊢[PRAAx] nthRootWitC q F R S C d z w0 u0 a0 b0 (succ s) ≐
      coeffAdd q F c (coeffMul q F R S zp (coeffNeg q F (coeffMul q F R S us a))) :=
  (congrFst (congrSnd (congrSnd (nrCert_succ q F R S C d z w0 u0 a0 b0 s)))).eqTrans
    ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))

theorem nthRootWitZp_succ (q F R S C d z w0 u0 a0 b0 s : PTm n) :
    let zp := nthRootWitZp q F R S C d z w0 u0 a0 b0 s
    Γ ⊢[PRAAx] nthRootWitZp q F R S C d z w0 u0 a0 b0 (succ s) ≐
      coeffMul q F R S zp (coeffMul q F R S z zp) :=
  (congrSnd (congrSnd (congrSnd (nrCert_succ q F R S C d z w0 u0 a0 b0 s)))).eqTrans
    ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))

/-- Quantifier-free quadratic invariant formula for `d`-th root Newton/Hensel lifting. -/
def nthRootInvFm (q F R S C d z w0 u0 a0 b0 s : PTm n) : Fm PTm n :=
  let ws := nthRootIter q F R S C d w0 u0 s
  let us := nthRootInvIter q F R S C d w0 u0 s
  let a := nthRootWitA q F R S C d z w0 u0 a0 b0 s
  let b := nthRootWitB q F R S C d z w0 u0 a0 b0 s
  let c := nthRootWitC q F R S C d z w0 u0 a0 b0 s
  let zp := nthRootWitZp q F R S C d z w0 u0 a0 b0 s
  let zk := coeffMul q F R S z zp
  coeffScale q F one ws ≐ ws ⋏
  coeffScale q F one us ≐ us ⋏
  coeffSub q F (coeffPower q F R S ws d) C ≐ coeffMul q F R S zk a ⋏
  coeffSub q F (coeffUnit q F R S)
    (coeffMul q F R S (coeffScale q F d (coeffPower q F R S ws (pred d))) us) ≐
      coeffMul q F R S zk b ⋏
  ws ≐ coeffAdd q F w0 (coeffMul q F R S z c) ⋏
  zk ≐ coeffPower q F R S z (pw two s)

theorem subst_nthRootInvFm {m : ℕ} (σ : Fin n → PTm m) (q F R S C d z w0 u0 a0 b0 s : PTm n) :
    Fm.subst (nthRootInvFm q F R S C d z w0 u0 a0 b0 s) σ =
      nthRootInvFm (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S)
        (Syn.subst σ C) (Syn.subst σ d) (Syn.subst σ z) (Syn.subst σ w0) (Syn.subst σ u0)
        (Syn.subst σ a0) (Syn.subst σ b0) (Syn.subst σ s) := by
  simp only [nthRootInvFm, Fm.subst_and, Fm.subst_eq, subst_coeffScale, subst_nthRootIter,
    subst_nthRootInvIter, subst_nthRootWitA, subst_nthRootWitB, subst_nthRootWitC,
    subst_nthRootWitZp, subst_coeffPower, subst_coeffMul, subst_coeffSub, subst_coeffUnit,
    subst_coeffAdd, LeanProofs.IPRA.PTm.subst_pred, pw, subst_ap2,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

theorem nthRootInvFm_QF (q F R S C d z w0 u0 a0 b0 s : PTm n) :
    (nthRootInvFm q F R S C d z w0 u0 a0 b0 s).QF := by
  simp [nthRootInvFm, Fm.QF]

variable [ModularCoefficients] [UnitalCoefficients]

/-- Quadratic invariant across all `d`-th root Newton steps `s`. -/
theorem nth_root_invariant (q F R S C d z w0 u0 a0 b0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hw0 : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale q F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S w0 d) C ≐ coeffMul q F R S z a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (coeffScale q F d (coeffPower q F R S w0 (pred d))) u0) ≐
        coeffMul q F R S z b0) :
    Γ ⊢[PRAAx] nthRootInvFm q F R S C d z w0 u0 a0 b0 s := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct s using [subst_nthRootInvFm, nthRootInvFm_QF]
  · refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_))))
    · exact (scalar_right_congr q F one (nthRootIter_zero _ _ _ _ _ _ _ _)).eqTrans
        (hw0.eqTrans (nthRootIter_zero _ _ _ _ _ _ _ _).eqSymm)
    · exact (scalar_right_congr q F one (nthRootInvIter_zero _ _ _ _ _ _ _ _)).eqTrans
        (hu0.eqTrans (nthRootInvIter_zero _ _ _ _ _ _ _ _).eqSymm)
    · have hz0 : Γ ⊢[PRAAx] coeffMul q F R S z (nthRootWitZp q F R S C d z w0 u0 a0 b0 zero) ≐ z :=
        (mul_pair_congr q F R S (.eqRefl z) (nthRootWitZp_zero q F R S C d z w0 u0 a0 b0)).eqTrans
          (coeff_mul_unit_of_red q F R S z hq hF hR hz)
      refine (coeffSub_congr q F (coeff_power_congr q F R S (nthRootIter_zero _ _ _ _ _ _ _ _) (.eqRefl d))
        (.eqRefl C)).eqTrans ?_
      exact hf0.eqTrans (mul_pair_congr q F R S hz0.eqSymm (nthRootWitA_zero _ _ _ _ _ _ _ _ _ _ _).eqSymm)
    · have hz0 : Γ ⊢[PRAAx] coeffMul q F R S z (nthRootWitZp q F R S C d z w0 u0 a0 b0 zero) ≐ z :=
        (mul_pair_congr q F R S (.eqRefl z) (nthRootWitZp_zero q F R S C d z w0 u0 a0 b0)).eqTrans
          (coeff_mul_unit_of_red q F R S z hq hF hR hz)
      refine (coeffSub_congr q F (.eqRefl _) (mul_pair_congr q F R S
        (scalar_right_congr q F d (coeff_power_congr q F R S (nthRootIter_zero _ _ _ _ _ _ _ _) (.eqRefl _)))
        (nthRootInvIter_zero _ _ _ _ _ _ _ _))).eqTrans ?_
      exact hinv0.eqTrans (mul_pair_congr q F R S hz0.eqSymm (nthRootWitB_zero _ _ _ _ _ _ _ _ _ _ _).eqSymm)
    · have hc0 : Γ ⊢[PRAAx] coeffMul q F R S z (nthRootWitC q F R S C d z w0 u0 a0 b0 zero) ≐ coeffZero q F :=
        (mul_pair_congr q F R S (.eqRefl z) (nthRootWitC_zero q F R S C d z w0 u0 a0 b0)).eqTrans
          (empty_product q F R S z)
      exact (nthRootIter_zero _ _ _ _ _ _ _ _).eqTrans
        ((coeff_add_zero_of_red q F w0 pos hw0).eqSymm.eqTrans (sum_congr q F (.eqRefl w0) hc0.eqSymm))
    · exact (mul_pair_congr q F R S (.eqRefl z) (nthRootWitZp_zero q F R S C d z w0 u0 a0 b0)).eqTrans
        ((coeff_mul_unit_of_red q F R S z hq hF hR hz).eqTrans
          ((coeff_power_one_of_red q F R S z hq hF hR hz).eqSymm.eqTrans
            (coeff_power_congr q F R S (.eqRefl z) (pw_zero two).eqSymm)))
  · ipra_step [ih] with [hq, hF, hR, hd, pos] using [subst_nthRootInvFm, pw]
    ipra_scope k sh Δ shifting [q, F, R, S, C, d, z, w0, u0, a0, b0]
    let mul := coeffMul q' F' R' S'
    let ws := nthRootIter q' F' R' S' C' d' w0' u0' k
    let us := nthRootInvIter q' F' R' S' C' d' w0' u0' k
    let a := nthRootWitA q' F' R' S' C' d' z' w0' u0' a0' b0' k
    let b := nthRootWitB q' F' R' S' C' d' z' w0' u0' a0' b0' k
    let c := nthRootWitC q' F' R' S' C' d' z' w0' u0' a0' b0' k
    let zp := nthRootWitZp q' F' R' S' C' d' z' w0' u0' a0' b0' k
    let zk := mul z' zp
    let zk1 := mul z' (nthRootWitZp q' F' R' S' C' d' z' w0' u0' a0' b0' (succ k))
    unfold nthRootInvFm at ih
    have hws_red := ih.andE₁
    have hfa := ih.andE₂.andE₂.andE₁
    have hinvb := ih.andE₂.andE₂.andE₂.andE₁
    have hwc := ih.andE₂.andE₂.andE₂.andE₂.andE₁
    have hzkp := ih.andE₂.andE₂.andE₂.andE₂.andE₂
    have hw_succ := nthRootIter_succ (Γ := Δ) q' F' R' S' C' d' w0' u0' k
    have hu_succ := nthRootInvIter_succ (Γ := Δ) q' F' R' S' C' d' w0' u0' k
    have ha_succ := nthRootWitA_succ (Γ := Δ) q' F' R' S' C' d' z' w0' u0' a0' b0' k
    have hb_succ := nthRootWitB_succ (Γ := Δ) q' F' R' S' C' d' z' w0' u0' a0' b0' k
    have hc_succ := nthRootWitC_succ (Γ := Δ) q' F' R' S' C' d' z' w0' u0' a0' b0' k
    have hzp_succ := nthRootWitZp_succ (Γ := Δ) q' F' R' S' C' d' z' w0' u0' a0' b0' k
    have hstep := nth_root_step_quadratic (Γ := Δ) q' F' R' S' C' d' ws us zk a b hq hF hR hd hws_red hfa hinvb
    have hzk_sq : Δ ⊢[PRAAx] mul zk zk ≐ zk1 :=
      (coeff_mul_assoc q' F' R' S' z' zp zk hq hF hR).eqTrans
        (mul_pair_congr q' F' R' S' (.eqRefl z') hzp_succ.eqSymm)
    have hpow2 : Δ ⊢[PRAAx] pw two k + pw two k ≐ pw two (succ k) :=
      (by ipra_ring : Δ ⊢[PRAAx] pw two k + pw two k ≐ pw two k * two).eqTrans (pw_succ two k).eqSymm
    have hzk1_pow : Δ ⊢[PRAAx] zk1 ≐ coeffPower q' F' R' S' z' (pw two (succ k)) :=
      hzk_sq.eqSymm.eqTrans ((mul_pair_congr q' F' R' S' hzkp hzkp).eqTrans
        ((coeff_power_add q' F' R' S' z' (pw two k) (pw two k) hq hF hR).eqSymm.eqTrans
          (coeff_power_congr q' F' R' S' (.eqRefl z') hpow2)))
    refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ hzk1_pow))))
    · exact (scalar_right_congr q' F' one hw_succ).eqTrans (hstep.andE₁.eqTrans hw_succ.eqSymm)
    · exact (scalar_right_congr q' F' one hu_succ).eqTrans (hstep.andE₂.andE₁.eqTrans hu_succ.eqSymm)
    · exact (coeffSub_congr q' F' (coeff_power_congr q' F' R' S' hw_succ (.eqRefl d')) (.eqRefl C')).eqTrans
        (hstep.andE₂.andE₂.andE₂.andE₁.eqTrans (mul_pair_congr q' F' R' S' hzk_sq ha_succ.eqSymm))
    · exact (coeffSub_congr q' F' (.eqRefl _)
          (mul_pair_congr q' F' R' S'
            (scalar_right_congr q' F' d' (coeff_power_congr q' F' R' S' hw_succ (.eqRefl _)))
            hu_succ)).eqTrans
        (hstep.andE₂.andE₂.andE₂.andE₂.eqTrans (mul_pair_congr q' F' R' S' hzk_sq hb_succ.eqSymm))
    · let dd := coeffNeg q' F' (mul us a)
      refine hw_succ.eqTrans (hstep.andE₂.andE₂.andE₁.eqTrans ?_)
      refine (sum_congr q' F' hwc (.eqRefl (mul zk dd))).eqTrans ?_
      refine (add_assoc_vec q' F' w0' (mul z' c) (mul (mul z' zp) dd) pos).eqTrans ?_
      refine sum_congr q' F' (.eqRefl w0') ?_
      refine (sum_congr q' F' (.eqRefl _) (coeff_mul_assoc q' F' R' S' z' zp dd hq hF hR)).eqTrans ?_
      exact (mul_add_vec q' F' R' S' z' c (mul zp dd) pos).eqSymm.eqTrans
        (mul_pair_congr q' F' R' S' (.eqRefl z') hc_succ.eqSymm)

/-- Constructive exact Hensel `d`-th root lift `W^d = C` modulo `(z)` with `z^K = 0`. -/
theorem nth_root_hensel_exact (q F R S C d z K w0 u0 a0 b0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (hC : Γ ⊢[PRAAx] coeffScale q F one C ≐ C)
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hw0 : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale q F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S w0 d) C ≐ coeffMul q F R S z a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (coeffScale q F d (coeffPower q F R S w0 (pred d))) u0) ≐
        coeffMul q F R S z b0) :
    let W := nthRootIter q F R S C d w0 u0 K
    let U := nthRootInvIter q F R S C d w0 u0 K
    let WitC := nthRootWitC q F R S C d z w0 u0 a0 b0 K
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffScale q F one U ≐ U ⋏
      coeffPower q F R S W d ≐ C ⋏
      coeffMul q F R S (coeffScale q F d (coeffPower q F R S W (pred d))) U ≐ coeffUnit q F R S ⋏
      W ≐ coeffAdd q F w0 (coeffMul q F R S z WitC) := by
  intro W U WitC
  have pos := le_trans Common.one_le_two hq
  have hinv := nth_root_invariant q F R S C d z w0 u0 a0 b0 K hq hF hR hd hz hw0 hu0 hf0 hinv0
  unfold nthRootInvFm at hinv
  have hW_red := hinv.andE₁
  have hU_red := hinv.andE₂.andE₁
  have hfa := hinv.andE₂.andE₂.andE₁
  have hinvb := hinv.andE₂.andE₂.andE₂.andE₁
  have hwc := hinv.andE₂.andE₂.andE₂.andE₂.andE₁
  have hzkp := hinv.andE₂.andE₂.andE₂.andE₂.andE₂
  have hzpow : Γ ⊢[PRAAx] coeffPower q F R S z (pw two K) ≐ coeffZero q F :=
    coeff_power_zero_of_le q F R S z K (pw two K) hq hF hR hzK (le_pw_two K)
  have hzk0 : Γ ⊢[PRAAx] coeffMul q F R S z (nthRootWitZp q F R S C d z w0 u0 a0 b0 K) ≐ coeffZero q F :=
    hzkp.eqTrans hzpow
  have hSubF0 : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S W d) C ≐ coeffZero q F :=
    hfa.eqTrans ((mul_pair_congr q F R S hzk0 (.eqRefl _)).eqTrans (empty_left_product q F R S _))
  have hWdC : Γ ⊢[PRAAx] coeffPower q F R S W d ≐ C :=
    coeff_eq_of_sub_zero_of_red q F (coeffPower q F R S W d) C pos (one_fixes_power q F R S W d hq hF hR) hC hSubF0
  have hSubI0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (coeffScale q F d (coeffPower q F R S W (pred d))) U) ≐ coeffZero q F :=
    hinvb.eqTrans ((mul_pair_congr q F R S hzk0 (.eqRefl _)).eqTrans (empty_left_product q F R S _))
  have hDerivU : Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F d (coeffPower q F R S W (pred d))) U ≐
      coeffUnit q F R S :=
    (coeff_eq_of_sub_zero_of_red q F (coeffUnit q F R S) _ pos
      (coeff_unit_one q F R S hq hF hR) (one_product q F R S _ _ pos) hSubI0).eqSymm
  exact .andI hW_red (.andI hU_red (.andI hWdC (.andI hDerivU hwc)))

/-- Uniqueness of reduced `d`-th roots when `v - w ∈ (z)` and `d • w^{d - 1}` is invertible modulo
`(z)`, with `z^K = 0`. -/
theorem nth_root_hensel_unique_at (q F R S C d z K v w u diff b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hv : Γ ⊢[PRAAx] coeffScale q F one v ≐ v)
    (hw : Γ ⊢[PRAAx] coeffScale q F one w ≐ w)
    (hfv : Γ ⊢[PRAAx] coeffPower q F R S v d ≐ C)
    (hfw : Γ ⊢[PRAAx] coeffPower q F R S w d ≐ C)
    (hdiff : Γ ⊢[PRAAx] coeffSub q F v w ≐ coeffMul q F R S z diff)
    (hinv : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (coeffScale q F d (coeffPower q F R S w (pred d))) u) ≐
        coeffMul q F R S z b) :
    Γ ⊢[PRAAx] v ≐ w := by
  have pos := le_trans Common.one_le_two hq
  let mul := coeffMul q F R S
  let unit := coeffUnit q F R S
  let h := coeffSub q F v w
  let df := coeffScale q F d (coeffPower q F R S w (pred d))
  let Q := powerTaylorQuot q F R S w h d
  have hh_red : Γ ⊢[PRAAx] coeffScale q F one h ≐ h := coeff_sub_red q F v w pos hv
  have hunit_red : Γ ⊢[PRAAx] coeffScale q F one unit ≐ unit := coeff_unit_one q F R S hq hF hR
  have hC_red : Γ ⊢[PRAAx] coeffScale q F one C ≐ C :=
    (scalar_right_congr q F one hfw.eqSymm).eqTrans
      ((one_fixes_power q F R S w d hq hF hR).eqTrans hfw)
  have hwh : Γ ⊢[PRAAx] coeffAdd q F w h ≐ v :=
    (add_comm_vec q F w h).eqTrans (coeff_sub_add_cancel_of_red q F v w pos hv hw)
  have hfv0 : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S v d) C ≐ coeffZero q F :=
    (coeffSub_congr q F hfv (.eqRefl C)).eqTrans (coeff_sub_self_of_red q F C pos hC_red)
  have hfw0 : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S w d) C ≐ coeffZero q F :=
    (coeffSub_congr q F hfw (.eqRefl C)).eqTrans (coeff_sub_self_of_red q F C pos hC_red)
  have hf_add : Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F (coeffSub q F (coeffPower q F R S w d) C) (mul df h))
      (mul (mul h h) Q) ≐ coeffZero q F :=
    (power_sub_taylor q F R S w h C d hq hF hR hd).eqSymm.eqTrans
      ((coeffSub_congr q F (coeff_power_congr q F R S hwh (.eqRefl d)) (.eqRefl C)).eqTrans hfv0)
  have hquad0 : Γ ⊢[PRAAx] coeffAdd q F (mul df h) (mul (mul h h) Q) ≐ coeffZero q F :=
    (sum_congr q F (coeff_zero_add_of_red q F (mul df h) pos (one_product q F R S df h pos)).eqSymm
        (.eqRefl _)).eqTrans
      ((sum_congr q F (sum_congr q F hfw0.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans hf_add)
  have hu_quad0 : Γ ⊢[PRAAx] coeffAdd q F (mul u (mul df h)) (mul u (mul (mul h h) Q)) ≐ coeffZero q F :=
    (mul_add_vec q F R S u (mul df h) (mul (mul h h) Q) pos).eqSymm.eqTrans
      ((mul_pair_congr q F R S (.eqRefl u) hquad0).eqTrans
        ((coeff_mul_comm q F R S u (coeffZero q F) pos hF).eqTrans (empty_left_product q F R S u)))
  have hdfu_eq : Γ ⊢[PRAAx] mul df u ≐ coeffSub q F unit (mul z b) := by
    have p1 : Γ ⊢[PRAAx] coeffSub q F unit (coeffSub q F unit (mul df u)) ≐ mul df u :=
      (sum_congr q F (.eqRefl _) (coeff_neg_add q F unit (coeffNeg q F (mul df u)) pos)).eqTrans
        ((add_assoc_vec q F unit (coeffNeg q F unit) (coeffNeg q F (coeffNeg q F (mul df u))) pos).eqSymm.eqTrans
          ((sum_congr q F (coeff_add_neg_of_red q F unit pos hunit_red)
              (coeff_neg_neg_of_red q F (mul df u) pos (one_product q F R S df u pos))).eqTrans
            (coeff_zero_add_of_red q F (mul df u) pos (one_product q F R S df u pos))))
    exact p1.eqSymm.eqTrans (coeffSub_congr q F (.eqRefl _) hinv)
  have hterm1 : Γ ⊢[PRAAx] mul u (mul df h) ≐ coeffSub q F h (mul (mul z b) h) := by
    refine (coeff_mul_assoc q F R S u df h hq hF hR).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S ((coeff_mul_comm q F R S u df pos hF).eqTrans hdfu_eq) (.eqRefl h)).eqTrans ?_
    exact (coeff_mul_sub_left q F R S unit (mul z b) h pos).eqTrans
      (coeffSub_congr q F (coeff_unit_mul_of_red q F R S h hq hF hR hh_red) (.eqRefl _))
  let P := mul diff (mul u Q)
  have hterm2 : Γ ⊢[PRAAx] mul u (mul (mul h h) Q) ≐ mul (mul z P) h := by
    refine (coeff_mul_assoc q F R S u (mul h h) Q hq hF hR).eqSymm.eqTrans ?_
    refine (coeff_mul_comm q F R S (mul u (mul h h)) Q pos hF).eqTrans ?_
    refine (coeff_mul_assoc q F R S Q u (mul h h) hq hF hR).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S (coeff_mul_comm q F R S Q u pos hF) (.eqRefl _)).eqTrans ?_
    refine (coeff_mul_assoc q F R S (mul u Q) h h hq hF hR).eqSymm.eqTrans ?_
    refine mul_pair_congr q F R S ?_ (.eqRefl h)
    refine (coeff_mul_comm q F R S (mul u Q) h pos hF).eqTrans ?_
    exact (mul_pair_congr q F R S hdiff (.eqRefl (mul u Q))).eqTrans
      (coeff_mul_assoc q F R S z diff (mul u Q) hq hF hR)
  let N := coeffSub q F (mul z b) (mul z P)
  have h1N_h : Γ ⊢[PRAAx] mul (coeffSub q F unit N) h ≐ coeffZero q F := by
    have hsub : Γ ⊢[PRAAx] mul (coeffSub q F unit N) h ≐
        coeffAdd q F (coeffSub q F h (mul (mul z b) h)) (mul (mul z P) h) := by
      refine (coeff_mul_sub_left q F R S unit N h pos).eqTrans ?_
      refine (coeffSub_congr q F (coeff_unit_mul_of_red q F R S h hq hF hR hh_red)
        (coeff_mul_sub_left q F R S (mul z b) (mul z P) h pos)).eqTrans ?_
      refine (sum_congr q F (.eqRefl h)
        (coeff_neg_add q F (mul (mul z b) h) (coeffNeg q F (mul (mul z P) h)) pos)).eqTrans ?_
      refine (add_assoc_vec q F h (coeffNeg q F (mul (mul z b) h))
          (coeffNeg q F (coeffNeg q F (mul (mul z P) h))) pos).eqSymm.eqTrans ?_
      exact sum_congr q F (.eqRefl _) (coeff_neg_neg_of_red q F (mul (mul z P) h) pos
        (one_product q F R S _ _ pos))
    exact hsub.eqTrans ((sum_congr q F hterm1.eqSymm hterm2.eqSymm).eqTrans hu_quad0)
  have hNK : Γ ⊢[PRAAx] coeffPower q F R S N K ≐ coeffZero q F := by
    have hNz : Γ ⊢[PRAAx] N ≐ mul z (coeffSub q F b P) :=
      (coeff_mul_sub_right q F R S z b P pos hF).eqSymm
    exact (coeff_power_congr q F R S hNz (.eqRefl K)).eqTrans
      ((coeff_power_product q F R S z (coeffSub q F b P) K hq hF hR).eqTrans
        ((mul_pair_congr q F R S hzK (.eqRefl _)).eqTrans (empty_left_product q F R S _)))
  exact coeff_eq_of_sub_zero_of_red q F v w pos hv hw
    (nakayama_zero_of_mul_sub q F R S N K h hq hF hR hh_red hNK h1N_h)

/-- Uniqueness of reduced `d`-th roots sharing the same base point `(w0, u0)` modulo `(z)` with
`z^K = 0`. -/
theorem nth_root_hensel_unique (q F R S C d z K w0 u0 b0 c1 c2 v w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hw0_red : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0)
    (hv : Γ ⊢[PRAAx] coeffScale q F one v ≐ v)
    (hw : Γ ⊢[PRAAx] coeffScale q F one w ≐ w)
    (hfv : Γ ⊢[PRAAx] coeffPower q F R S v d ≐ C)
    (hfw : Γ ⊢[PRAAx] coeffPower q F R S w d ≐ C)
    (hv0 : Γ ⊢[PRAAx] v ≐ coeffAdd q F w0 (coeffMul q F R S z c1))
    (hw0 : Γ ⊢[PRAAx] w ≐ coeffAdd q F w0 (coeffMul q F R S z c2))
    (hinv0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (coeffScale q F d (coeffPower q F R S w0 (pred d))) u0) ≐
        coeffMul q F R S z b0) :
    Γ ⊢[PRAAx] v ≐ w := by
  have pos := le_trans Common.one_le_two hq
  let mul := coeffMul q F R S
  have hdiff : Γ ⊢[PRAAx] coeffSub q F v w ≐ mul z (coeffSub q F c1 c2) := by
    refine (coeffSub_congr q F hv0 hw0).eqTrans ?_
    refine (sum_congr q F (.eqRefl _) (coeff_neg_add q F w0 (mul z c2) pos)).eqTrans ?_
    refine (add_assoc_vec q F (coeffAdd q F w0 (mul z c1)) (coeffNeg q F w0) (coeffNeg q F (mul z c2)) pos).eqSymm.eqTrans ?_
    have hc1 : Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F w0 (mul z c1)) (coeffNeg q F w0) ≐ mul z c1 := by
      refine (add_assoc_vec q F w0 (mul z c1) (coeffNeg q F w0) pos).eqTrans ?_
      refine (sum_congr q F (.eqRefl w0) (add_comm_vec q F (mul z c1) (coeffNeg q F w0))).eqTrans ?_
      refine (add_assoc_vec q F w0 (coeffNeg q F w0) (mul z c1) pos).eqSymm.eqTrans ?_
      exact (sum_congr q F (coeff_add_neg_of_red q F w0 pos hw0_red) (.eqRefl _)).eqTrans
        (coeff_zero_add_of_red q F (mul z c1) pos (one_product q F R S z c1 pos))
    exact (sum_congr q F hc1 (.eqRefl _)).eqTrans (coeff_mul_sub_right q F R S z c1 c2 pos hF).eqSymm
  let D2 := coeffScale q F d (powerFirstQuot q F R S w0 (mul z c2) (pred d))
  have hderiv : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (mul (coeffScale q F d (coeffPower q F R S w (pred d))) u0) ≐
      mul z (coeffSub q F b0 (mul c2 (mul D2 u0))) := by
    have hdx : Γ ⊢[PRAAx] mul (coeffScale q F d (coeffPower q F R S w (pred d))) u0 ≐
        coeffAdd q F (mul (coeffScale q F d (coeffPower q F R S w0 (pred d))) u0)
          (mul z (mul c2 (mul D2 u0))) := by
      refine (mul_pair_congr q F R S
        ((scalar_right_congr q F d (coeff_power_congr q F R S hw0 (.eqRefl _))).eqTrans
          (power_deriv_add_first q F R S w0 (mul z c2) d hq hF hR)) (.eqRefl u0)).eqTrans ?_
      refine (add_mul_vec q F R S _ (mul (mul z c2) D2) u0 pos).eqTrans ?_
      refine sum_congr q F (.eqRefl _) ?_
      exact (coeff_mul_assoc q F R S (mul z c2) D2 u0 hq hF hR).eqTrans
        (coeff_mul_assoc q F R S z c2 (mul D2 u0) hq hF hR)
    refine (coeffSub_congr q F (.eqRefl _) hdx).eqTrans ?_
    refine (sum_congr q F (.eqRefl _) (coeff_neg_add q F _ _ pos)).eqTrans ?_
    refine (add_assoc_vec q F (coeffUnit q F R S) _ _ pos).eqSymm.eqTrans ?_
    exact (sum_congr q F hinv0 (coeff_mul_neg_right q F R S z (mul c2 (mul D2 u0)) pos hF).eqSymm).eqTrans
      (mul_add_vec q F R S z b0 (coeffNeg q F (mul c2 (mul D2 u0))) pos).eqSymm
  exact nth_root_hensel_unique_at q F R S C d z K v w u0 (coeffSub q F c1 c2)
    (coeffSub q F b0 (mul c2 (mul D2 u0))) hq hF hR hd hzK hv hw hfv hfw hdiff hderiv

/-- Any `coeffHom` commutes with `nthRootNextW`. -/
theorem coeff_map_nthRootNextW (φ : PTm 2) (q F R S q' F' R' S' x C d w u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (nthRootNextW q F R S C d w u) x ≐
      nthRootNextW q' F' R' S' (inst2 φ C x) d (inst2 φ w x) (inst2 φ u x) := by
  refine (coeff_map_sub φ q F R S q' F' R' S' x w _ hq hF hR hq' hF' hR' hom).eqTrans ?_
  refine coeffSub_congr q' F' (.eqRefl _) ?_
  refine (coeff_map_mul φ q F R S q' F' R' S' x u _ hom).eqTrans ?_
  refine mul_pair_congr q' F' R' S' (.eqRefl _) ?_
  exact (coeff_map_sub φ q F R S q' F' R' S' x _ C hq hF hR hq' hF' hR' hom).eqTrans
    (coeffSub_congr q' F' (coeff_map_power φ q F R S q' F' R' S' x w d hom) (.eqRefl _))

/-- Any `coeffHom` commutes with `nthRootNextU`. -/
theorem coeff_map_nthRootNextU (φ : PTm 2) (q F R S q' F' R' S' x C d w u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (nthRootNextU q F R S C d w u) x ≐
      nthRootNextU q' F' R' S' (inst2 φ C x) d (inst2 φ w x) (inst2 φ u x) := by
  let w' := nthRootNextW q F R S C d w u
  have hw' := coeff_map_nthRootNextW φ q F R S q' F' R' S' x C d w u hq hF hR hq' hF' hR' hom
  refine (coeff_map_mul φ q F R S q' F' R' S' x u _ hom).eqTrans ?_
  refine mul_pair_congr q' F' R' S' (.eqRefl _) ?_
  refine (coeff_map_sub φ q F R S q' F' R' S' x _ _ hq hF hR hq' hF' hR' hom).eqTrans ?_
  refine coeffSub_congr q' F' ?_ ?_
  · exact (coeff_map_scale_of_hom φ q F R S q' F' R' S' x two (coeffUnit q F R S)
        hq hF hR hq' hF' hR' hom).eqTrans
      (scalar_right_congr q' F' two hom.andE₂.andE₁)
  · refine (coeff_map_mul φ q F R S q' F' R' S' x _ u hom).eqTrans ?_
    refine mul_pair_congr q' F' R' S' ?_ (.eqRefl _)
    exact (coeff_map_scale_of_hom φ q F R S q' F' R' S' x d (coeffPower q F R S w' (pred d))
        hq hF hR hq' hF' hR' hom).eqTrans
      (scalar_right_congr q' F' d
        ((coeff_map_power φ q F R S q' F' R' S' x w' (pred d) hom).eqTrans
          (coeff_power_congr q' F' R' S' hw' (.eqRefl (pred d)))))

private theorem coeff_map_nthRoot_both (φ : PTm 2) (q F R S q' F' R' S' x C d w0 u0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] (inst2 φ (nthRootIter q F R S C d w0 u0 s) x ≐
        nthRootIter q' F' R' S' (inst2 φ C x) d (inst2 φ w0 x) (inst2 φ u0 x) s) ⋏
      (inst2 φ (nthRootInvIter q F R S C d w0 u0 s) x ≐
        nthRootInvIter q' F' R' S' (inst2 φ C x) d (inst2 φ w0 x) (inst2 φ u0 x) s) := by
  ipra_induct s using [subst_inst2, subst_nthRootIter, subst_nthRootInvIter]
  · exact .andI
      ((congrInst2 φ (nthRootIter_zero q F R S C d w0 u0) (.eqRefl x)).eqTrans
        (nthRootIter_zero q' F' R' S' (inst2 φ C x) d (inst2 φ w0 x) (inst2 φ u0 x)).eqSymm)
      ((congrInst2 φ (nthRootInvIter_zero q F R S C d w0 u0) (.eqRefl x)).eqTrans
        (nthRootInvIter_zero q' F' R' S' (inst2 φ C x) d (inst2 φ w0 x) (inst2 φ u0 x)).eqSymm)
  · ipra_step [ih] with [hq, hF, hR, hq', hF', hR', hom] using
      [subst_coeffHom, subst_inst2, subst_nthRootIter, subst_nthRootInvIter, pw]
    ipra_scope k sh Δ shifting [q1 := q, F1 := F, R1 := R, S1 := S,
      q'1 := q', F'1 := F', R'1 := R', S'1 := S', x1 := x, C1 := C, d1 := d, w01 := w0, u01 := u0]
    let rw := nthRootIter q1 F1 R1 S1 C1 d1 w01 u01 k
    let ru := nthRootInvIter q1 F1 R1 S1 C1 d1 w01 u01 k
    let rwt := nthRootIter q'1 F'1 R'1 S'1 (inst2 φ C1 x1) d1 (inst2 φ w01 x1) (inst2 φ u01 x1) k
    let rut := nthRootInvIter q'1 F'1 R'1 S'1 (inst2 φ C1 x1) d1 (inst2 φ w01 x1) (inst2 φ u01 x1) k
    have ihW := ih.andE₁
    have ihU := ih.andE₂
    have hw_step : Δ ⊢[PRAAx] nthRootNextW q'1 F'1 R'1 S'1 (inst2 φ C1 x1) d1 (inst2 φ rw x1) (inst2 φ ru x1) ≐
        nthRootNextW q'1 F'1 R'1 S'1 (inst2 φ C1 x1) d1 rwt rut := by
      ipra_rw [ihW, ihU] using [subst_nthRootNextW]
    have hu_step : Δ ⊢[PRAAx] nthRootNextU q'1 F'1 R'1 S'1 (inst2 φ C1 x1) d1 (inst2 φ rw x1) (inst2 φ ru x1) ≐
        nthRootNextU q'1 F'1 R'1 S'1 (inst2 φ C1 x1) d1 rwt rut := by
      ipra_rw [ihW, ihU] using [subst_nthRootNextU]
    refine .andI ?_ ?_
    · exact (congrInst2 φ (nthRootIter_succ q1 F1 R1 S1 C1 d1 w01 u01 k) (.eqRefl x1)).eqTrans
        ((coeff_map_nthRootNextW φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 C1 d1 rw ru
            hq hF hR hq' hF' hR' hom).eqTrans
          (hw_step.eqTrans (nthRootIter_succ q'1 F'1 R'1 S'1 (inst2 φ C1 x1) d1
            (inst2 φ w01 x1) (inst2 φ u01 x1) k).eqSymm))
    · exact (congrInst2 φ (nthRootInvIter_succ q1 F1 R1 S1 C1 d1 w01 u01 k) (.eqRefl x1)).eqTrans
        ((coeff_map_nthRootNextU φ q1 F1 R1 S1 q'1 F'1 R'1 S'1 x1 C1 d1 rw ru
            hq hF hR hq' hF' hR' hom).eqTrans
          (hu_step.eqTrans (nthRootInvIter_succ q'1 F'1 R'1 S'1 (inst2 φ C1 x1) d1
            (inst2 φ w01 x1) (inst2 φ u01 x1) k).eqSymm))

/-- Any `coeffHom` commutes with `nthRootIter`. -/
theorem coeff_map_nthRootIter (φ : PTm 2) (q F R S q' F' R' S' x C d w0 u0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (nthRootIter q F R S C d w0 u0 s) x ≐
      nthRootIter q' F' R' S' (inst2 φ C x) d (inst2 φ w0 x) (inst2 φ u0 x) s :=
  (coeff_map_nthRoot_both φ q F R S q' F' R' S' x C d w0 u0 s hq hF hR hq' hF' hR' hom).andE₁

/-- Any `coeffHom` commutes with `nthRootInvIter`. -/
theorem coeff_map_nthRootInvIter (φ : PTm 2) (q F R S q' F' R' S' x C d w0 u0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (nthRootInvIter q F R S C d w0 u0 s) x ≐
      nthRootInvIter q' F' R' S' (inst2 φ C x) d (inst2 φ w0 x) (inst2 φ u0 x) s :=
  (coeff_map_nthRoot_both φ q F R S q' F' R' S' x C d w0 u0 s hq hF hR hq' hF' hR' hom).andE₂

end NthRootHensel

/-! ## Section 4: Arithmetic Applications (Uniformizer Normalization, Roots of Unity, Square Roots) -/

section RootsOfUnityAndUniformizer

variable [Coefficients] [ModularCoefficients] [UnitalCoefficients]

omit [ModularCoefficients] [UnitalCoefficients] in
/-- Every power of `coeffUnit` equals `coeffUnit`. -/
theorem coeff_power_unit_base (q F R S d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffUnit q F R S) d ≐ coeffUnit q F R S := by
  ipra_induct d using [subst_coeffPower, subst_coeffUnit]
  · exact coeff_power_zero q F R S (coeffUnit q F R S)
  · ipra_step [ih] with [hq, hF, hR] using [subst_coeffPower, subst_coeffUnit, pw]
    ipra_rw [coeff_power_succ, ih] using [subst_coeffMul]
    exact unit_square _ _ _ _ hq hF hR

omit [ModularCoefficients] [UnitalCoefficients] in
/-- `-(c • A) = c • (-A)` in modular coefficient algebras. -/
theorem coeff_neg_scale (q F c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffNeg q F (coeffScale q F c A) ≐ coeffScale q F c (coeffNeg q F A) :=
  (scale_mul q F (pred q) c A hq).eqTrans
    ((coeff_scale_congr_scalar q F A (mul_comm (pred q) c)).eqTrans
      (scale_mul q F c (pred q) A hq).eqSymm)

omit [ModularCoefficients] in
/-- When `X^e = p • U0` (`e ≥ 1`) and `U0 · V0 = 1`, any scalar multiple `p • A` factors through
`X` as `X · (X^{e - 1} · (V0 · A))`. -/
theorem scale_p_eq_mul_param (q F R S p X e U0 V0 A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (he : Γ ⊢[PRAAx] le one e)
    (hXe : Γ ⊢[PRAAx] coeffPower q F R S X e ≐ coeffScale q F p U0)
    (hUV : Γ ⊢[PRAAx] coeffMul q F R S U0 V0 ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffScale q F p A ≐
      coeffMul q F R S X (coeffMul q F R S (coeffPower q F R S X (pred e)) (coeffMul q F R S V0 A)) := by
  have pos := le_trans Common.one_le_two hq
  let mul := coeffMul q F R S
  have h1 : Γ ⊢[PRAAx] coeffScale q F p A ≐ mul (coeffUnit q F R S) (coeffScale q F p A) :=
    (coeff_unit_mul_of_red q F R S (coeffScale q F p A) hq hF hR
      (coeff_scale_one_scale q F p A pos)).eqSymm
  have h2 : Γ ⊢[PRAAx] mul (mul U0 V0) (coeffScale q F p A) ≐ mul (coeffScale q F p U0) (mul V0 A) := by
    refine (coeff_mul_assoc q F R S U0 V0 (coeffScale q F p A) hq hF hR).eqTrans ?_
    refine (mul_pair_congr q F R S (.eqRefl U0) (coeff_scalar_right q F R S p V0 A pos hF)).eqTrans ?_
    exact (coeff_scalar_right q F R S p U0 (mul V0 A) pos hF).eqTrans
      (coeff_scalar_left q F R S p U0 (mul V0 A) pos).eqSymm
  have hXe_succ : Γ ⊢[PRAAx] coeffPower q F R S X e ≐ mul X (coeffPower q F R S X (pred e)) :=
    (coeff_power_congr q F R S (.eqRefl X) (Common.pos_of_one_le he)).eqTrans
      ((coeff_power_succ q F R S X (pred e)).eqTrans
        (coeff_mul_comm q F R S (coeffPower q F R S X (pred e)) X pos hF))
  refine h1.eqTrans ((mul_pair_congr q F R S hUV.eqSymm (.eqRefl (coeffScale q F p A))).eqTrans ?_)
  refine h2.eqTrans ((mul_pair_congr q F R S hXe.eqSymm (.eqRefl (mul V0 A))).eqTrans ?_)
  exact (mul_pair_congr q F R S hXe_succ (.eqRefl (mul V0 A))).eqTrans
    (coeff_mul_assoc q F R S X (coeffPower q F R S X (pred e)) (mul V0 A) hq hF hR)

omit [UnitalCoefficients] in
/-- When `a * a_inv ≡ 1 (mod p)` (`p ≥ 2`), `1 - (a * a_inv) • 1 = p • (- (quo (a * a_inv) p • 1))`. -/
theorem unit_sub_scale_mul_of_rem_one (q F R S p a a_inv : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hrem : Γ ⊢[PRAAx] rem (a * a_inv) p ≐ one) :
    Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (coeffScale q F (a * a_inv) (coeffUnit q F R S)) ≐
      coeffScale q F p (coeffNeg q F (coeffScale q F (quo (a * a_inv) p) (coeffUnit q F R S))) := by
  have pos := le_trans Common.one_le_two hq
  have hp1 := le_trans Common.one_le_two hp
  let u := coeffUnit q F R S
  let Q := quo (a * a_inv) p
  let B := coeffScale q F p (coeffScale q F Q u)
  have huRed : Γ ⊢[PRAAx] coeffScale q F one u ≐ u := coeff_unit_one q F R S hq hF hR
  have hdiv : Γ ⊢[PRAAx] a * a_inv ≐ p * Q + one :=
    (div_mod_at (x := a * a_inv) (Common.pos_of_one_le hp1)).andE₁.eqTrans
      (congrAdd (.eqRefl (p * Q)) hrem)
  have hs : Γ ⊢[PRAAx] coeffScale q F (a * a_inv) u ≐ coeffAdd q F u B :=
    (coeff_scale_congr_scalar q F u hdiv).eqTrans
      ((scalar_add_vec q F (p * Q) one u pos).eqTrans
        ((add_comm_vec q F (coeffScale q F (p * Q) u) (coeffScale q F one u)).eqTrans
          (sum_congr q F huRed (scale_mul q F p Q u pos).eqSymm)))
  have hBRed : Γ ⊢[PRAAx] coeffScale q F one B ≐ B := coeff_scale_one_scale q F p (coeffScale q F Q u) pos
  have hSubAdd : Γ ⊢[PRAAx] coeffSub q F u (coeffAdd q F u B) ≐ coeffNeg q F B :=
    (sum_congr q F (.eqRefl u) (coeff_neg_add q F u B pos)).eqTrans
      ((add_assoc_vec q F u (coeffNeg q F u) (coeffNeg q F B) pos).eqSymm.eqTrans
        ((sum_congr q F (coeff_add_neg_of_red q F u pos huRed) (.eqRefl (coeffNeg q F B))).eqTrans
          (coeff_zero_add_of_red q F (coeffNeg q F B) pos (coeff_neg_red q F B pos))))
  exact (coeffSub_congr q F (.eqRefl u) hs).eqTrans
    (hSubAdd.eqTrans (coeff_neg_scale q F p (coeffScale q F Q u) pos))

/-- Parameter-ideal form of `unit_sub_scale_mul_of_rem_one` when `X^e = p • U0` and `U0 · V0 = 1`. -/
theorem unit_sub_scale_mul_of_param_rem_one (q F R S p X e U0 V0 a a_inv : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (he : Γ ⊢[PRAAx] le one e)
    (hXe : Γ ⊢[PRAAx] coeffPower q F R S X e ≐ coeffScale q F p U0)
    (hUV : Γ ⊢[PRAAx] coeffMul q F R S U0 V0 ≐ coeffUnit q F R S)
    (hrem : Γ ⊢[PRAAx] rem (a * a_inv) p ≐ one) :
    let b0 := coeffMul q F R S (coeffPower q F R S X (pred e))
      (coeffMul q F R S V0 (coeffNeg q F (coeffScale q F (quo (a * a_inv) p) (coeffUnit q F R S))))
    Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (coeffScale q F (a * a_inv) (coeffUnit q F R S)) ≐
      coeffMul q F R S X b0 :=
  (unit_sub_scale_mul_of_rem_one q F R S p a a_inv hp hq hF hR hrem).eqTrans
    (scale_p_eq_mul_param q F R S p X e U0 V0 _ hq hF hR he hXe hUV)

/-- Constructive exact `d`-th root `W` of `1 + z · a0` (modulo `(z)` with `z^K = 0`), together with
its explicit inverse `W_inv` and congruence `W = 1 + z · WitC`. -/
theorem hensel_nth_root_of_one_add (q F R S z K d d_inv a0 b_d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hd : Γ ⊢[PRAAx] le one d)
    (hb_d : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (coeffScale q F (d * d_inv) (coeffUnit q F R S)) ≐
      coeffMul q F R S z b_d) :
    let C := coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S z a0)
    let w0 := coeffUnit q F R S
    let u0 := coeffScale q F d_inv (coeffUnit q F R S)
    let W := nthRootIter q F R S C d w0 u0 K
    let WitC := nthRootWitC q F R S C d z w0 u0 (coeffNeg q F a0) b_d K
    let W_inv := geometric q F R S (coeffNeg q F (coeffMul q F R S z WitC)) K
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffScale q F one W_inv ≐ W_inv ⋏
      coeffPower q F R S W d ≐ C ⋏
      coeffMul q F R S W W_inv ≐ coeffUnit q F R S ⋏
      W ≐ coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S z WitC) := by
  intro C w0 u0 W WitC W_inv
  have pos := le_trans Common.one_le_two hq
  have huRed : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0 := coeff_unit_one q F R S hq hF hR
  have hu0Red : Γ ⊢[PRAAx] coeffScale q F one u0 ≐ u0 := coeff_scale_one_scale q F d_inv w0 pos
  have hCRed : Γ ⊢[PRAAx] coeffScale q F one C ≐ C :=
    coeff_scale_one_add q F w0 (coeffMul q F R S z a0) pos huRed (one_product q F R S z a0 pos)
  have hf0 : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S w0 d) C ≐
      coeffMul q F R S z (coeffNeg q F a0) := by
    have hpow1 := coeff_power_unit_base q F R S d hq hF hR
    have hSub : Γ ⊢[PRAAx] coeffSub q F w0 C ≐ coeffNeg q F (coeffMul q F R S z a0) :=
      (sum_congr q F (.eqRefl w0) (coeff_neg_add q F w0 (coeffMul q F R S z a0) pos)).eqTrans
        ((add_assoc_vec q F w0 (coeffNeg q F w0) (coeffNeg q F (coeffMul q F R S z a0)) pos).eqSymm.eqTrans
          ((sum_congr q F (coeff_add_neg_of_red q F w0 pos huRed)
              (.eqRefl (coeffNeg q F (coeffMul q F R S z a0)))).eqTrans
            (coeff_zero_add_of_red q F _ pos (coeff_neg_red q F _ pos))))
    exact (coeffSub_congr q F hpow1 (.eqRefl C)).eqTrans
      (hSub.eqTrans (coeff_mul_neg_right q F R S z a0 pos hF).eqSymm)
  have hinv0 : Γ ⊢[PRAAx] coeffSub q F w0
      (coeffMul q F R S (coeffScale q F d (coeffPower q F R S w0 (pred d))) u0) ≐
        coeffMul q F R S z b_d := by
    have hprod : Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F d (coeffPower q F R S w0 (pred d))) u0 ≐
        coeffScale q F (d * d_inv) w0 :=
      (mul_pair_congr q F R S (scalar_right_congr q F d (coeff_power_unit_base q F R S (pred d) hq hF hR))
          (.eqRefl u0)).eqTrans
        ((coeff_scalar_left q F R S d w0 u0 pos).eqTrans
          ((scalar_right_congr q F d ((coeff_scalar_right q F R S d_inv w0 w0 pos hF).eqTrans
              (scalar_right_congr q F d_inv (unit_square q F R S hq hF hR)))).eqTrans
            (scale_mul q F d d_inv w0 pos)))
    exact (coeffSub_congr q F (.eqRefl w0) hprod).eqTrans hb_d
  have hLift := nth_root_hensel_exact q F R S C d z K w0 u0 (coeffNeg q F a0) b_d
    hq hF hR hd hCRed hz hzK huRed hu0Red hf0 hinv0
  have hW_red := hLift.andE₁
  have hWdC := hLift.andE₂.andE₂.andE₁
  have hWc := hLift.andE₂.andE₂.andE₂.andE₂
  have hWinv_red : Γ ⊢[PRAAx] coeffScale q F one W_inv ≐ W_inv :=
    geometric_red q F R S (coeffNeg q F (coeffMul q F R S z WitC)) K hq hF hR
  have hInv : Γ ⊢[PRAAx] coeffMul q F R S W W_inv ≐ coeffUnit q F R S :=
    (mul_pair_congr q F R S hWc (.eqRefl W_inv)).eqTrans
      (geometric_mul_one_add q F R S (coeffMul q F R S z WitC) K hq hF hR
        (one_product q F R S z WitC pos)
        ((coeff_power_product q F R S z WitC K hq hF hR).eqTrans
          ((mul_pair_congr q F R S hzK (.eqRefl _)).eqTrans (empty_left_product q F R S _))))
  exact .andI hW_red (.andI hWinv_red (.andI hWdC (.andI hInv hWc)))

/-- Uniqueness of reduced `d`-th roots `v, w` of `1 + z · a0` with `v ≡ 1, w ≡ 1 (mod z)`. -/
theorem hensel_nth_root_of_one_add_unique (q F R S z K d d_inv a0 b_d c1 c2 v w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hd : Γ ⊢[PRAAx] le one d)
    (hb_d : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (coeffScale q F (d * d_inv) (coeffUnit q F R S)) ≐
      coeffMul q F R S z b_d)
    (hv : Γ ⊢[PRAAx] coeffScale q F one v ≐ v)
    (hw : Γ ⊢[PRAAx] coeffScale q F one w ≐ w)
    (hfv : Γ ⊢[PRAAx] coeffPower q F R S v d ≐
      coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S z a0))
    (hfw : Γ ⊢[PRAAx] coeffPower q F R S w d ≐
      coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S z a0))
    (hv0 : Γ ⊢[PRAAx] v ≐ coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S z c1))
    (hw0 : Γ ⊢[PRAAx] w ≐ coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S z c2)) :
    Γ ⊢[PRAAx] v ≐ w := by
  have pos := le_trans Common.one_le_two hq
  let w0 := coeffUnit q F R S
  let u0 := coeffScale q F d_inv (coeffUnit q F R S)
  let C := coeffAdd q F w0 (coeffMul q F R S z a0)
  have huRed : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0 := coeff_unit_one q F R S hq hF hR
  have hinv0 : Γ ⊢[PRAAx] coeffSub q F w0
      (coeffMul q F R S (coeffScale q F d (coeffPower q F R S w0 (pred d))) u0) ≐
        coeffMul q F R S z b_d := by
    have hprod : Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F d (coeffPower q F R S w0 (pred d))) u0 ≐
        coeffScale q F (d * d_inv) w0 :=
      (mul_pair_congr q F R S (scalar_right_congr q F d (coeff_power_unit_base q F R S (pred d) hq hF hR))
          (.eqRefl u0)).eqTrans
        ((coeff_scalar_left q F R S d w0 u0 pos).eqTrans
          ((scalar_right_congr q F d ((coeff_scalar_right q F R S d_inv w0 w0 pos hF).eqTrans
              (scalar_right_congr q F d_inv (unit_square q F R S hq hF hR)))).eqTrans
            (scale_mul q F d d_inv w0 pos)))
    exact (coeffSub_congr q F (.eqRefl w0) hprod).eqTrans hb_d
  exact nth_root_hensel_unique q F R S C d z K w0 u0 b_d c1 c2 v w hq hF hR hd hzK huRed
    hv hw hfv hfw hv0 hw0 hinv0

/-- Uniformizer normalization modulo `p^k`: given `X^D = p • U1` (`U1 · V1 = 1`), `U2 = U1 + X · δ`
reduced, `D ≥ 1`, and `rem (D * d_inv) p = 1`, constructs an explicit unit `W` (with inverse `W_inv`)
such that `X' := W · X` satisfies `(X')^D = p • U2`, `X' ≡ X (mod X^2)`, and `W_inv · X' = X`. -/
theorem parameter_uniformizer_normalize (p k F R S X D U1 V1 U2 d_inv delta : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hD : Γ ⊢[PRAAx] le one D)
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXD : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U1)
    (hUV1 : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U1 V1 ≐ coeffUnit (pw p k) F R S)
    (hU2_red : Γ ⊢[PRAAx] coeffScale (pw p k) F one U2 ≐ U2)
    (hU2 : Γ ⊢[PRAAx] U2 ≐ coeffAdd (pw p k) F U1 (coeffMul (pw p k) F R S X delta))
    (hDinv : Γ ⊢[PRAAx] rem (D * d_inv) p ≐ one) :
    let q := pw p k
    let mul := coeffMul q F R S
    let a0 := mul delta V1
    let C := coeffAdd q F (coeffUnit q F R S) (mul X a0)
    let w0 := coeffUnit q F R S
    let u0 := coeffScale q F d_inv w0
    let b_d := mul (coeffPower q F R S X (pred D))
      (mul V1 (coeffNeg q F (coeffScale q F (quo (D * d_inv) p) w0)))
    let W := nthRootIter q F R S C D w0 u0 (D * k)
    let WitC := nthRootWitC q F R S C D X w0 u0 (coeffNeg q F a0) b_d (D * k)
    let W_inv := geometric q F R S (coeffNeg q F (mul X WitC)) (D * k)
    let X' := mul W X
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffScale q F one W_inv ≐ W_inv ⋏
      coeffScale q F one X' ≐ X' ⋏
      mul W W_inv ≐ coeffUnit q F R S ⋏
      coeffPower q F R S X' D ≐ coeffScale q F p U2 ⋏
      X' ≐ coeffAdd q F X (mul (mul X X) WitC) ⋏
      mul W_inv X' ≐ X := by
  intro q mul a0 C w0 u0 b_d W WitC W_inv X'
  have pos := le_trans Common.one_le_two hq
  have hXK : Γ ⊢[PRAAx] coeffPower q F R S X (D * k) ≐ coeffZero q F :=
    coeff_parameter_nilpotent p k F R S X D U1 hq hF hR hXD
  have hb_d := unit_sub_scale_mul_of_param_rem_one q F R S p X D U1 V1 D d_inv
    hp hq hF hR hD hXD hUV1 hDinv
  have hNth := hensel_nth_root_of_one_add q F R S X (D * k) D d_inv a0 b_d
    hq hF hR hX hXK hD hb_d
  have hW_red := hNth.andE₁
  have hWinv_red := hNth.andE₂.andE₁
  have hWD := hNth.andE₂.andE₂.andE₁
  have hWW_inv := hNth.andE₂.andE₂.andE₂.andE₁
  have hWc := hNth.andE₂.andE₂.andE₂.andE₂
  have hC_eq : Γ ⊢[PRAAx] C ≐ mul U2 V1 :=
    (sum_congr q F hUV1.eqSymm (coeff_mul_assoc q F R S X delta V1 hq hF hR).eqSymm).eqTrans
      ((add_mul_vec q F R S U1 (mul X delta) V1 pos).eqSymm.eqTrans
        (mul_pair_congr q F R S hU2.eqSymm (.eqRefl V1)))
  have hX'D : Γ ⊢[PRAAx] coeffPower q F R S X' D ≐ coeffScale q F p U2 := by
    refine (coeff_power_product q F R S W X D hq hF hR).eqTrans ?_
    refine (mul_pair_congr q F R S (hWD.eqTrans hC_eq) hXD).eqTrans ?_
    refine (coeff_mul_comm q F R S (mul U2 V1) (coeffScale q F p U1) pos hF).eqTrans ?_
    refine (coeff_scalar_left q F R S p U1 (mul U2 V1) pos).eqTrans ?_
    refine scalar_right_congr q F p ?_
    refine (coeff_mul_assoc_swap12 q F R S U1 U2 V1 hq hF hR).eqTrans ?_
    exact (mul_pair_congr q F R S (.eqRefl U2) hUV1).eqTrans
      (coeff_mul_unit_of_red q F R S U2 hq hF hR hU2_red)
  have hX'_red : Γ ⊢[PRAAx] coeffScale q F one X' ≐ X' := one_product q F R S W X pos
  have hX'_cong : Γ ⊢[PRAAx] X' ≐ coeffAdd q F X (mul (mul X X) WitC) := by
    refine (mul_pair_congr q F R S hWc (.eqRefl X)).eqTrans ?_
    refine (add_mul_vec q F R S w0 (mul X WitC) X pos).eqTrans ?_
    refine sum_congr q F (coeff_unit_mul_of_red q F R S X hq hF hR hX) ?_
    exact (mul_pair_congr q F R S (coeff_mul_comm q F R S X WitC pos hF) (.eqRefl X)).eqTrans
      ((coeff_mul_assoc q F R S WitC X X hq hF hR).eqTrans (coeff_mul_comm q F R S WitC (mul X X) pos hF))
  have hRecover : Γ ⊢[PRAAx] mul W_inv X' ≐ X :=
    (coeff_mul_assoc q F R S W_inv W X hq hF hR).eqSymm.eqTrans
      ((mul_pair_congr q F R S (coeff_mul_comm q F R S W_inv W pos hF) (.eqRefl X)).eqTrans
        ((mul_pair_congr q F R S hWW_inv (.eqRefl X)).eqTrans (coeff_unit_mul_of_red q F R S X hq hF hR hX)))
  exact .andI hW_red (.andI hWinv_red (.andI hX'_red (.andI hWW_inv (.andI hX'D (.andI hX'_cong hRecover)))))

/-- Constructive lifting of an approximate `H`-th root of unity modulo `(z)` (`w0^H = 1 + z · a0`,
`1 - (H * H_inv) • 1 = z · b_H`, `z^K = 0`, `H ≥ 1`) to an exact `H`-th root `W` with `W^H = 1`,
`W = w0 + z · WitC`, and `W · W^{H - 1} = 1`. -/
theorem hensel_root_of_unity (q F R S z K H H_inv w0 a0 b_H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hH : Γ ⊢[PRAAx] le one H)
    (hw0 : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0)
    (hw0_pow : Γ ⊢[PRAAx] coeffPower q F R S w0 H ≐
      coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S z a0))
    (hH_inv : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffScale q F (H * H_inv) (coeffUnit q F R S)) ≐ coeffMul q F R S z b_H) :
    let unit := coeffUnit q F R S
    let u0 := coeffScale q F H_inv w0
    let b0 := coeffSub q F b_H (coeffScale q F (H * H_inv) a0)
    let W := nthRootIter q F R S unit H w0 u0 K
    let WitC := nthRootWitC q F R S unit H z w0 u0 a0 b0 K
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffPower q F R S W H ≐ unit ⋏
      coeffMul q F R S W (coeffPower q F R S W (pred H)) ≐ unit ⋏
      W ≐ coeffAdd q F w0 (coeffMul q F R S z WitC) := by
  intro unit u0 b0 W WitC
  have pos := le_trans Common.one_le_two hq
  have hunitRed : Γ ⊢[PRAAx] coeffScale q F one unit ≐ unit := coeff_unit_one q F R S hq hF hR
  have hu0Red : Γ ⊢[PRAAx] coeffScale q F one u0 ≐ u0 := coeff_scale_one_scale q F H_inv w0 pos
  have hf0 : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S w0 H) unit ≐ coeffMul q F R S z a0 :=
    (coeffSub_congr q F hw0_pow (.eqRefl unit)).eqTrans
      ((sum_congr q F (add_comm_vec q F unit (coeffMul q F R S z a0)) (.eqRefl _)).eqTrans
        (coeff_add_sub_cancel_of_red q F (coeffMul q F R S z a0) unit pos
          (one_product q F R S z a0 pos) hunitRed))
  have hinv0 : Γ ⊢[PRAAx] coeffSub q F unit
      (coeffMul q F R S (coeffScale q F H (coeffPower q F R S w0 (pred H))) u0) ≐
        coeffMul q F R S z b0 := by
    have hprod_step : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S w0 (pred H)) w0 ≐
        coeffAdd q F unit (coeffMul q F R S z a0) :=
      (coeff_power_succ q F R S w0 (pred H)).eqSymm.eqTrans
        ((coeff_power_congr q F R S (.eqRefl w0) (Common.pos_of_one_le hH).eqSymm).eqTrans hw0_pow)
    have hprod : Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F H (coeffPower q F R S w0 (pred H))) u0 ≐
        coeffAdd q F (coeffScale q F (H * H_inv) unit)
          (coeffMul q F R S z (coeffScale q F (H * H_inv) a0)) := by
      refine (coeff_scalar_left q F R S H _ u0 pos).eqTrans ?_
      refine (scalar_right_congr q F H (coeff_scalar_right q F R S H_inv _ w0 pos hF)).eqTrans ?_
      refine (scale_mul q F H H_inv _ pos).eqTrans ?_
      refine (scalar_right_congr q F (H * H_inv) hprod_step).eqTrans ?_
      exact (scalar_sum_vec q F (H * H_inv) unit (coeffMul q F R S z a0) pos).eqTrans
        (sum_congr q F (.eqRefl _) (coeff_scalar_right q F R S (H * H_inv) z a0 pos hF).eqSymm)
    refine (coeffSub_congr q F (.eqRefl unit) hprod).eqTrans ?_
    refine (sum_congr q F (.eqRefl unit) (coeff_neg_add q F _ _ pos)).eqTrans ?_
    refine (add_assoc_vec q F unit (coeffNeg q F (coeffScale q F (H * H_inv) unit)) _ pos).eqSymm.eqTrans ?_
    exact (sum_congr q F hH_inv (coeff_mul_neg_right q F R S z (coeffScale q F (H * H_inv) a0) pos hF).eqSymm).eqTrans
      (mul_add_vec q F R S z b_H (coeffNeg q F (coeffScale q F (H * H_inv) a0)) pos).eqSymm
  have hNth := nth_root_hensel_exact q F R S unit H z K w0 u0 a0 b0 hq hF hR hH hunitRed hz hzK hw0 hu0Red hf0 hinv0
  have hW_red := hNth.andE₁
  have hWH := hNth.andE₂.andE₂.andE₁
  have hWc := hNth.andE₂.andE₂.andE₂.andE₂
  have hW_mul_pred : Γ ⊢[PRAAx] coeffMul q F R S W (coeffPower q F R S W (pred H)) ≐ unit :=
    (coeff_mul_comm q F R S W (coeffPower q F R S W (pred H)) pos hF).eqTrans
      ((coeff_power_succ q F R S W (pred H)).eqSymm.eqTrans
        ((coeff_power_congr q F R S (.eqRefl W) (Common.pos_of_one_le hH).eqSymm).eqTrans hWH))
  exact .andI hW_red (.andI hWH (.andI hW_mul_pred hWc))

/-- Uniqueness of reduced `H`-th roots of unity `v, w` congruent modulo `(z)` to `w0`. -/
theorem hensel_root_of_unity_unique (q F R S z K H H_inv w0 a0 b_H c1 c2 v w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hH : Γ ⊢[PRAAx] le one H)
    (hw0_red : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0)
    (hw0_pow : Γ ⊢[PRAAx] coeffPower q F R S w0 H ≐
      coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S z a0))
    (hH_inv : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffScale q F (H * H_inv) (coeffUnit q F R S)) ≐ coeffMul q F R S z b_H)
    (hv : Γ ⊢[PRAAx] coeffScale q F one v ≐ v)
    (hw : Γ ⊢[PRAAx] coeffScale q F one w ≐ w)
    (hfv : Γ ⊢[PRAAx] coeffPower q F R S v H ≐ coeffUnit q F R S)
    (hfw : Γ ⊢[PRAAx] coeffPower q F R S w H ≐ coeffUnit q F R S)
    (hv0 : Γ ⊢[PRAAx] v ≐ coeffAdd q F w0 (coeffMul q F R S z c1))
    (hw0 : Γ ⊢[PRAAx] w ≐ coeffAdd q F w0 (coeffMul q F R S z c2)) :
    Γ ⊢[PRAAx] v ≐ w := by
  have pos := le_trans Common.one_le_two hq
  let unit := coeffUnit q F R S
  let u0 := coeffScale q F H_inv w0
  let b0 := coeffSub q F b_H (coeffScale q F (H * H_inv) a0)
  have hinv0 : Γ ⊢[PRAAx] coeffSub q F unit
      (coeffMul q F R S (coeffScale q F H (coeffPower q F R S w0 (pred H))) u0) ≐
        coeffMul q F R S z b0 := by
    have hprod_step : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S w0 (pred H)) w0 ≐
        coeffAdd q F unit (coeffMul q F R S z a0) :=
      (coeff_power_succ q F R S w0 (pred H)).eqSymm.eqTrans
        ((coeff_power_congr q F R S (.eqRefl w0) (Common.pos_of_one_le hH).eqSymm).eqTrans hw0_pow)
    have hprod : Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F H (coeffPower q F R S w0 (pred H))) u0 ≐
        coeffAdd q F (coeffScale q F (H * H_inv) unit)
          (coeffMul q F R S z (coeffScale q F (H * H_inv) a0)) := by
      refine (coeff_scalar_left q F R S H _ u0 pos).eqTrans ?_
      refine (scalar_right_congr q F H (coeff_scalar_right q F R S H_inv _ w0 pos hF)).eqTrans ?_
      refine (scale_mul q F H H_inv _ pos).eqTrans ?_
      refine (scalar_right_congr q F (H * H_inv) hprod_step).eqTrans ?_
      exact (scalar_sum_vec q F (H * H_inv) unit (coeffMul q F R S z a0) pos).eqTrans
        (sum_congr q F (.eqRefl _) (coeff_scalar_right q F R S (H * H_inv) z a0 pos hF).eqSymm)
    refine (coeffSub_congr q F (.eqRefl unit) hprod).eqTrans ?_
    refine (sum_congr q F (.eqRefl unit) (coeff_neg_add q F _ _ pos)).eqTrans ?_
    refine (add_assoc_vec q F unit (coeffNeg q F (coeffScale q F (H * H_inv) unit)) _ pos).eqSymm.eqTrans ?_
    exact (sum_congr q F hH_inv (coeff_mul_neg_right q F R S z (coeffScale q F (H * H_inv) a0) pos hF).eqSymm).eqTrans
      (mul_add_vec q F R S z b_H (coeffNeg q F (coeffScale q F (H * H_inv) a0)) pos).eqSymm
  exact nth_root_hensel_unique q F R S unit H z K w0 u0 b0 c1 c2 v w
    hq hF hR hH hzK hw0_red hv hw hfv hfw hv0 hw0 hinv0

omit [ModularCoefficients] [UnitalCoefficients] in
/-- Product of `H`-th roots of unity is an `H`-th root of unity. -/
theorem hensel_root_of_unity_mul (q F R S H w1 w2 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hw1 : Γ ⊢[PRAAx] coeffPower q F R S w1 H ≐ coeffUnit q F R S)
    (hw2 : Γ ⊢[PRAAx] coeffPower q F R S w2 H ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffMul q F R S w1 w2) H ≐ coeffUnit q F R S :=
  (coeff_power_product q F R S w1 w2 H hq hF hR).eqTrans
    ((mul_pair_congr q F R S hw1 hw2).eqTrans (unit_square q F R S hq hF hR))

omit [ModularCoefficients] [UnitalCoefficients] in
/-- Any natural power of an `H`-th root of unity is an `H`-th root of unity. -/
theorem hensel_root_of_unity_pow (q F R S H w m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hw : Γ ⊢[PRAAx] coeffPower q F R S w H ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffPower q F R S w m) H ≐ coeffUnit q F R S :=
  (coeff_power_commute q F R S w m H hq hF hR).eqTrans
    ((coeff_power_congr q F R S hw (.eqRefl m)).eqTrans (coeff_power_unit_base q F R S m hq hF hR))

/-- Separated-power lifting: if `W ≡ w0 (mod z)` (`z^K = 0`) and `w0^j - 1` has approximate inverse
`t0` (`1 - (w0^j - 1) · t0 = z · d0`), then `W^j - 1` admits a reduced exact inverse `T`. -/
theorem hensel_root_of_unity_separated (q F R S z K w0 W C j t0 d0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd q F w0 (coeffMul q F R S z C))
    (ht0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (coeffSub q F (coeffPower q F R S w0 j) (coeffUnit q F R S)) t0) ≐
        coeffMul q F R S z d0) :
    let Q := powerFirstQuot q F R S w0 (coeffMul q F R S z C) j
    let diff := coeffSub q F d0 (coeffMul q F R S (coeffMul q F R S C Q) t0)
    let T := coeffMul q F R S t0 (geometric q F R S (coeffMul q F R S z diff) K)
    Γ ⊢[PRAAx] coeffScale q F one T ≐ T ⋏
      coeffMul q F R S (coeffSub q F (coeffPower q F R S W j) (coeffUnit q F R S)) T ≐
        coeffUnit q F R S := by
  intro Q diff T
  have pos := le_trans Common.one_le_two hq
  let mul := coeffMul q F R S
  let unit := coeffUnit q F R S
  have hWj : Γ ⊢[PRAAx] coeffPower q F R S W j ≐
      coeffAdd q F (coeffPower q F R S w0 j) (mul z (mul C Q)) :=
    (coeff_power_congr q F R S hW (.eqRefl j)).eqTrans
      ((coeff_power_add_first q F R S w0 (mul z C) j hq hF hR).eqTrans
        (sum_congr q F (.eqRefl _) (coeff_mul_assoc q F R S z C Q hq hF hR)))
  have hSubAdd : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S W j) unit ≐
      coeffAdd q F (coeffSub q F (coeffPower q F R S w0 j) unit) (mul z (mul C Q)) :=
    (coeffSub_congr q F hWj (.eqRefl unit)).eqTrans (coeff_add_sub_assoc q F _ _ unit pos)
  have hDef : Γ ⊢[PRAAx] coeffSub q F unit (mul (coeffSub q F (coeffPower q F R S W j) unit) t0) ≐
      mul z diff := by
    have hMul : Γ ⊢[PRAAx] mul (coeffSub q F (coeffPower q F R S W j) unit) t0 ≐
        coeffAdd q F (mul (coeffSub q F (coeffPower q F R S w0 j) unit) t0) (mul z (mul (mul C Q) t0)) :=
      (mul_pair_congr q F R S hSubAdd (.eqRefl t0)).eqTrans
        ((add_mul_vec q F R S _ (mul z (mul C Q)) t0 pos).eqTrans
          (sum_congr q F (.eqRefl _) (coeff_mul_assoc q F R S z (mul C Q) t0 hq hF hR)))
    refine (coeffSub_congr q F (.eqRefl unit) hMul).eqTrans ?_
    refine (sum_congr q F (.eqRefl unit) (coeff_neg_add q F _ _ pos)).eqTrans ?_
    refine (add_assoc_vec q F unit _ _ pos).eqSymm.eqTrans ?_
    exact (sum_congr q F ht0 (coeff_mul_neg_right q F R S z (mul (mul C Q) t0) pos hF).eqSymm).eqTrans
      (mul_add_vec q F R S z d0 (coeffNeg q F (mul (mul C Q) t0)) pos).eqSymm
  exact unit_lift_of_nilpotent_defect q F R S z K (coeffSub q F (coeffPower q F R S W j) unit) t0 diff
    hq hF hR hzK hDef

/-- Constructive `p`-adic Teichmüller / `H`-th root of unity lift modulo `p^k`. -/
theorem padic_root_of_unity (p k F R S H H_inv w0 a0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hH : Γ ⊢[PRAAx] le one H)
    (hHinv : Γ ⊢[PRAAx] rem (H * H_inv) p ≐ one)
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hw0_pow : Γ ⊢[PRAAx] coeffPower (pw p k) F R S w0 H ≐
      coeffAdd (pw p k) F (coeffUnit (pw p k) F R S) (coeffScale (pw p k) F p a0)) :
    let q := pw p k
    let unit := coeffUnit q F R S
    let z := coeffScale q F p unit
    let a0' := coeffScale q F one a0
    let b_H := coeffNeg q F (coeffScale q F (quo (H * H_inv) p) unit)
    let u0 := coeffScale q F H_inv w0
    let b0 := coeffSub q F b_H (coeffScale q F (H * H_inv) a0')
    let W := nthRootIter q F R S unit H w0 u0 k
    let WitC := nthRootWitC q F R S unit H z w0 u0 a0' b0 k
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffPower q F R S W H ≐ unit ⋏
      coeffMul q F R S W (coeffPower q F R S W (pred H)) ≐ unit ⋏
      W ≐ coeffAdd q F w0 (coeffScale q F p WitC) := by
  intro q unit z a0' b_H u0 b0 W WitC
  have hq := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z := coeff_scale_one_scale q F p unit pos
  have hzK : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F :=
    coeff_multiple_nilpotent p k F R S unit k hp hk hF hR (le_refl k)
  have ha0Scale : Γ ⊢[PRAAx] coeffScale q F p a0 ≐ coeffMul q F R S z a0' :=
    ((coeff_scale_congr_scalar q F a0 (Common.mul_one_right p).eqSymm).eqTrans
        (scale_mul q F p one a0 pos).eqSymm).eqTrans
      (coeff_scale_eq_mul_scaled_unit q F R S p a0' hq hF hR)
  have hw0_pow' : Γ ⊢[PRAAx] coeffPower q F R S w0 H ≐ coeffAdd q F unit (coeffMul q F R S z a0') :=
    hw0_pow.eqTrans (sum_congr q F (.eqRefl unit) ha0Scale)
  have hH_inv' : Γ ⊢[PRAAx] coeffSub q F unit (coeffScale q F (H * H_inv) unit) ≐
      coeffMul q F R S z b_H :=
    (unit_sub_scale_mul_of_rem_one q F R S p H H_inv hp hq hF hR hHinv).eqTrans
      (coeff_scale_eq_mul_scaled_unit q F R S p b_H hq hF hR)
  have hLift := hensel_root_of_unity q F R S z k H H_inv w0 a0' b_H hq hF hR hz hzK hH hw0 hw0_pow' hH_inv'
  have hWp : Γ ⊢[PRAAx] W ≐ coeffAdd q F w0 (coeffScale q F p WitC) :=
    hLift.andE₂.andE₂.andE₂.eqTrans
      (sum_congr q F (.eqRefl w0) (coeff_scale_eq_mul_scaled_unit q F R S p WitC hq hF hR).eqSymm)
  exact .andI hLift.andE₁ (.andI hLift.andE₂.andE₁ (.andI hLift.andE₂.andE₂.andE₁ hWp))

/-- Constructive uniformizer/parameter `H`-th root of unity lift modulo `p^k`, when
`X^e = p • U0` and `U0 · V0 = 1`. -/
theorem parameter_root_of_unity (p k F R S X e U0 V0 H H_inv w0 a0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (he : Γ ⊢[PRAAx] le one e)
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXe : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X e ≐ coeffScale (pw p k) F p U0)
    (hUV : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U0 V0 ≐ coeffUnit (pw p k) F R S)
    (hH : Γ ⊢[PRAAx] le one H)
    (hHinv : Γ ⊢[PRAAx] rem (H * H_inv) p ≐ one)
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hw0_pow : Γ ⊢[PRAAx] coeffPower (pw p k) F R S w0 H ≐
      coeffAdd (pw p k) F (coeffUnit (pw p k) F R S) (coeffMul (pw p k) F R S X a0)) :
    let q := pw p k
    let unit := coeffUnit q F R S
    let b_H := coeffMul q F R S (coeffPower q F R S X (pred e))
      (coeffMul q F R S V0 (coeffNeg q F (coeffScale q F (quo (H * H_inv) p) unit)))
    let u0 := coeffScale q F H_inv w0
    let b0 := coeffSub q F b_H (coeffScale q F (H * H_inv) a0)
    let W := nthRootIter q F R S unit H w0 u0 (e * k)
    let WitC := nthRootWitC q F R S unit H X w0 u0 a0 b0 (e * k)
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffPower q F R S W H ≐ unit ⋏
      coeffMul q F R S W (coeffPower q F R S W (pred H)) ≐ unit ⋏
      W ≐ coeffAdd q F w0 (coeffMul q F R S X WitC) := by
  intro q unit b_H u0 b0 W WitC
  have hXK : Γ ⊢[PRAAx] coeffPower q F R S X (e * k) ≐ coeffZero q F :=
    coeff_parameter_nilpotent p k F R S X e U0 hq hF hR hXe
  have hH_inv := unit_sub_scale_mul_of_param_rem_one q F R S p X e U0 V0 H H_inv
    hp hq hF hR he hXe hUV hHinv
  exact hensel_root_of_unity q F R S X (e * k) H H_inv w0 a0 b_H hq hF hR hX hXK hH hw0 hw0_pow hH_inv

/-- Separated-power specialization for uniformizer/parameter `H`-th roots of unity. -/
theorem parameter_root_of_unity_separated (p k F R S X e U0 V0 H H_inv w0 a0 j t0 d0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (he : Γ ⊢[PRAAx] le one e)
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXe : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X e ≐ coeffScale (pw p k) F p U0)
    (hUV : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U0 V0 ≐ coeffUnit (pw p k) F R S)
    (hH : Γ ⊢[PRAAx] le one H)
    (hHinv : Γ ⊢[PRAAx] rem (H * H_inv) p ≐ one)
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hw0_pow : Γ ⊢[PRAAx] coeffPower (pw p k) F R S w0 H ≐
      coeffAdd (pw p k) F (coeffUnit (pw p k) F R S) (coeffMul (pw p k) F R S X a0))
    (ht0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S (coeffSub (pw p k) F (coeffPower (pw p k) F R S w0 j)
        (coeffUnit (pw p k) F R S)) t0) ≐ coeffMul (pw p k) F R S X d0) :
    let q := pw p k
    let unit := coeffUnit q F R S
    let b_H := coeffMul q F R S (coeffPower q F R S X (pred e))
      (coeffMul q F R S V0 (coeffNeg q F (coeffScale q F (quo (H * H_inv) p) unit)))
    let u0 := coeffScale q F H_inv w0
    let b0 := coeffSub q F b_H (coeffScale q F (H * H_inv) a0)
    let W := nthRootIter q F R S unit H w0 u0 (e * k)
    let WitC := nthRootWitC q F R S unit H X w0 u0 a0 b0 (e * k)
    let Q := powerFirstQuot q F R S w0 (coeffMul q F R S X WitC) j
    let diff := coeffSub q F d0 (coeffMul q F R S (coeffMul q F R S WitC Q) t0)
    let T := coeffMul q F R S t0 (geometric q F R S (coeffMul q F R S X diff) (e * k))
    Γ ⊢[PRAAx] coeffScale q F one T ≐ T ⋏
      coeffMul q F R S (coeffSub q F (coeffPower q F R S W j) unit) T ≐ unit := by
  intro q unit b_H u0 b0 W WitC Q diff T
  have hXK : Γ ⊢[PRAAx] coeffPower q F R S X (e * k) ≐ coeffZero q F :=
    coeff_parameter_nilpotent p k F R S X e U0 hq hF hR hXe
  have hLift := parameter_root_of_unity p k F R S X e U0 V0 H H_inv w0 a0
    hp hq hF hR he hX hXe hUV hH hHinv hw0 hw0_pow
  exact hensel_root_of_unity_separated q F R S X (e * k) w0 W WitC j t0 d0
    hq hF hR hXK hLift.andE₂.andE₂.andE₂ ht0

omit [UnitalCoefficients] in
private theorem coeff_sub_telescope (q F A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffSub q F A B) (coeffSub q F B C) ≐ coeffSub q F A C :=
  (add_assoc_vec q F A (coeffNeg q F B) (coeffSub q F B C) hq).eqTrans
    ((sum_congr q F (.eqRefl A)
        ((add_assoc_vec q F (coeffNeg q F B) B (coeffNeg q F C) hq).eqSymm.eqTrans
          ((sum_congr q F ((add_comm_vec q F (coeffNeg q F B) B).eqTrans
              (coeff_add_neg_of_red q F B hq hB)) (.eqRefl (coeffNeg q F C))).eqTrans
            (coeff_zero_add_of_red q F (coeffNeg q F C) hq (coeff_neg_red q F C hq))))).eqTrans
      (.eqRefl (coeffSub q F A C)))

private theorem unit_sub_two_inv_sq_defect (q F R S z w0 t0 inv2 b2 b0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hb2 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffScale q F (two * inv2) (coeffUnit q F R S)) ≐ coeffMul q F R S z b2)
    (ht0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (coeffMul q F R S w0 t0) ≐
      coeffMul q F R S z b0) :
    let u0 := coeffScale q F inv2 t0
    Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (coeffScale q F two (coeffPower q F R S w0 (pred two))) u0) ≐
        coeffMul q F R S z (coeffAdd q F b2 (coeffScale q F (two * inv2) b0)) := by
  intro u0
  have pos := le_trans Common.one_le_two hq
  let mul := coeffMul q F R S
  let unit := coeffUnit q F R S
  let c := two * inv2
  have hSubOne : Γ ⊢[PRAAx] coeffSub q F (coeffScale q F c unit) (coeffScale q F c (mul w0 t0)) ≐
      mul z (coeffScale q F c b0) :=
    (sum_congr q F (.eqRefl (coeffScale q F c unit)) (coeff_neg_scale q F c (mul w0 t0) pos)).eqTrans
      ((scalar_sum_vec q F c unit (coeffNeg q F (mul w0 t0)) pos).eqSymm.eqTrans
        ((scalar_right_congr q F c ht0).eqTrans (coeff_scalar_right q F R S c z b0 pos hF).eqSymm))
  have hPred2 : Γ ⊢[PRAAx] coeffPower q F R S w0 (pred two) ≐ coeffScale q F one w0 :=
    (coeff_power_congr q F R S (.eqRefl w0) (pred_succ one)).eqTrans
      ((coeff_power_succ q F R S w0 zero).eqTrans
        ((mul_pair_congr q F R S (coeff_power_zero q F R S w0) (.eqRefl w0)).eqTrans
          (UnitalCoefficients.unit_action q F R S w0 hq hF hR)))
  have hProd : Γ ⊢[PRAAx] mul (coeffScale q F two (coeffPower q F R S w0 (pred two))) u0 ≐
      coeffScale q F c (mul w0 t0) :=
    (mul_pair_congr q F R S
        ((scalar_right_congr q F two hPred2).eqTrans
          ((scale_mul q F two one w0 pos).eqTrans
            (coeff_scale_congr_scalar q F w0 (Common.mul_one_right two))))
        (.eqRefl u0)).eqTrans
      ((coeff_scalar_left q F R S two w0 u0 pos).eqTrans
        ((scalar_right_congr q F two (coeff_scalar_right q F R S inv2 w0 t0 pos hF)).eqTrans
          (scale_mul q F two inv2 (mul w0 t0) pos)))
  refine (coeffSub_congr q F (.eqRefl unit) hProd).eqTrans ?_
  refine (coeff_sub_telescope q F unit (coeffScale q F c unit) (coeffScale q F c (mul w0 t0))
    pos (coeff_scale_one_scale q F c unit pos)).eqSymm.eqTrans ?_
  exact (sum_congr q F hb2 hSubOne).eqTrans
    (mul_add_vec q F R S z b2 (coeffScale q F c b0) pos).eqSymm

/-- Constructive `p`-adic square root lift modulo `p^k` (`W · W = C`, `(2 · W) · U = 1`,
`W ≡ w0 (mod p)`), given an odd-prime inverse `2 * inv2 ≡ 1 (mod p)` and approximate square root
`w0` with approximate inverse `t0` of `w0` modulo `p`. -/
theorem padic_square_root (p k F R S C inv2 w0 t0 a0 b0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hC : Γ ⊢[PRAAx] coeffScale (pw p k) F one C ≐ C)
    (h2inv : Γ ⊢[PRAAx] rem (two * inv2) p ≐ one)
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hw0_sq : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffMul (pw p k) F R S w0 w0) C ≐
      coeffScale (pw p k) F p a0)
    (ht0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S w0 t0) ≐ coeffScale (pw p k) F p b0) :
    let q := pw p k
    let unit := coeffUnit q F R S
    let z := coeffScale q F p unit
    let a0' := coeffScale q F one a0
    let b0' := coeffScale q F one b0
    let b2 := coeffNeg q F (coeffScale q F (quo (two * inv2) p) unit)
    let u0 := coeffScale q F inv2 t0
    let inv := coeffAdd q F b2 (coeffScale q F (two * inv2) b0')
    let W := nthRootIter q F R S C two w0 u0 k
    let U := nthRootInvIter q F R S C two w0 u0 k
    let WitC := nthRootWitC q F R S C two z w0 u0 a0' inv k
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffScale q F one U ≐ U ⋏
      coeffMul q F R S W W ≐ C ⋏
      coeffMul q F R S (coeffScale q F two W) U ≐ unit ⋏
      W ≐ coeffAdd q F w0 (coeffScale q F p WitC) := by
  intro q unit z a0' b0' b2 u0 inv W U WitC
  have hq := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z := coeff_scale_one_scale q F p unit pos
  have hzK : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F :=
    coeff_multiple_nilpotent p k F R S unit k hp hk hF hR (le_refl k)
  have hu0 : Γ ⊢[PRAAx] coeffScale q F one u0 ≐ u0 := coeff_scale_one_scale q F inv2 t0 pos
  have scaleP (y : PTm n) :
      Γ ⊢[PRAAx] coeffScale q F p y ≐ coeffMul q F R S z (coeffScale q F one y) :=
    ((coeff_scale_congr_scalar q F y (Common.mul_one_right p).eqSymm).eqTrans
        (scale_mul q F p one y pos).eqSymm).eqTrans
      (coeff_scale_eq_mul_scaled_unit q F R S p (coeffScale q F one y) hq hF hR)
  have hf0 : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S w0 two) C ≐ coeffMul q F R S z a0' :=
    (coeffSub_congr q F (coeff_power_two_eq_mul q F R S w0 hq hF hR hw0) (.eqRefl C)).eqTrans
      (hw0_sq.eqTrans (scaleP a0))
  have hb2 : Γ ⊢[PRAAx] coeffSub q F unit (coeffScale q F (two * inv2) unit) ≐
      coeffMul q F R S z b2 :=
    (unit_sub_scale_mul_of_rem_one q F R S p two inv2 hp hq hF hR h2inv).eqTrans
      (coeff_scale_eq_mul_scaled_unit q F R S p b2 hq hF hR)
  have hinv0 := unit_sub_two_inv_sq_defect q F R S z w0 t0 inv2 b2 b0' hq hF hR hb2 (ht0.eqTrans (scaleP b0))
  have hLift := nth_root_hensel_exact q F R S C two z k w0 u0 a0' inv
    hq hF hR Common.one_le_two hC hz hzK hw0 hu0 hf0 hinv0
  have hW_red := hLift.andE₁
  have hU_red := hLift.andE₂.andE₁
  have hWW : Γ ⊢[PRAAx] coeffMul q F R S W W ≐ C :=
    (coeff_power_two_eq_mul q F R S W hq hF hR hW_red).eqSymm.eqTrans hLift.andE₂.andE₂.andE₁
  have hDerivU : Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F two W) U ≐ unit :=
    (mul_pair_congr q F R S
        (scalar_right_congr q F two
          ((coeff_power_one_of_red q F R S W hq hF hR hW_red).eqSymm.eqTrans
            (coeff_power_congr q F R S (.eqRefl W) (pred_succ one).eqSymm)))
        (.eqRefl U)).eqTrans
      hLift.andE₂.andE₂.andE₂.andE₁
  have hWp : Γ ⊢[PRAAx] W ≐ coeffAdd q F w0 (coeffScale q F p WitC) :=
    hLift.andE₂.andE₂.andE₂.andE₂.eqTrans
      (sum_congr q F (.eqRefl w0) (coeff_scale_eq_mul_scaled_unit q F R S p WitC hq hF hR).eqSymm)
  exact .andI hW_red (.andI hU_red (.andI hWW (.andI hDerivU hWp)))

/-- Constructive uniformizer/parameter square root lift modulo `p^k` when `X^e = p • U0`,
`U0 · V0 = 1`, and `rem (2 * inv2) p = 1`. -/
theorem parameter_square_root (p k F R S X e U0 V0 C inv2 w0 t0 a0 b0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (he : Γ ⊢[PRAAx] le one e)
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXe : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X e ≐ coeffScale (pw p k) F p U0)
    (hUV : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U0 V0 ≐ coeffUnit (pw p k) F R S)
    (hC : Γ ⊢[PRAAx] coeffScale (pw p k) F one C ≐ C)
    (h2inv : Γ ⊢[PRAAx] rem (two * inv2) p ≐ one)
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hw0_sq : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffMul (pw p k) F R S w0 w0) C ≐
      coeffMul (pw p k) F R S X a0)
    (ht0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S w0 t0) ≐ coeffMul (pw p k) F R S X b0) :
    let q := pw p k
    let unit := coeffUnit q F R S
    let b2 := coeffMul q F R S (coeffPower q F R S X (pred e))
      (coeffMul q F R S V0 (coeffNeg q F (coeffScale q F (quo (two * inv2) p) unit)))
    let u0 := coeffScale q F inv2 t0
    let inv := coeffAdd q F b2 (coeffScale q F (two * inv2) b0)
    let W := nthRootIter q F R S C two w0 u0 (e * k)
    let U := nthRootInvIter q F R S C two w0 u0 (e * k)
    let WitC := nthRootWitC q F R S C two X w0 u0 a0 inv (e * k)
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffScale q F one U ≐ U ⋏
      coeffMul q F R S W W ≐ C ⋏
      coeffMul q F R S (coeffScale q F two W) U ≐ unit ⋏
      W ≐ coeffAdd q F w0 (coeffMul q F R S X WitC) := by
  intro q unit b2 u0 inv W U WitC
  have pos := le_trans Common.one_le_two hq
  have hXK : Γ ⊢[PRAAx] coeffPower q F R S X (e * k) ≐ coeffZero q F :=
    coeff_parameter_nilpotent p k F R S X e U0 hq hF hR hXe
  have hu0 : Γ ⊢[PRAAx] coeffScale q F one u0 ≐ u0 := coeff_scale_one_scale q F inv2 t0 pos
  have hf0 : Γ ⊢[PRAAx] coeffSub q F (coeffPower q F R S w0 two) C ≐ coeffMul q F R S X a0 :=
    (coeffSub_congr q F (coeff_power_two_eq_mul q F R S w0 hq hF hR hw0) (.eqRefl C)).eqTrans hw0_sq
  have hb2 := unit_sub_scale_mul_of_param_rem_one q F R S p X e U0 V0 two inv2
    hp hq hF hR he hXe hUV h2inv
  have hinv0 := unit_sub_two_inv_sq_defect q F R S X w0 t0 inv2 b2 b0 hq hF hR hb2 ht0
  have hLift := nth_root_hensel_exact q F R S C two X (e * k) w0 u0 a0 inv
    hq hF hR Common.one_le_two hC hX hXK hw0 hu0 hf0 hinv0
  have hW_red := hLift.andE₁
  have hU_red := hLift.andE₂.andE₁
  have hWW : Γ ⊢[PRAAx] coeffMul q F R S W W ≐ C :=
    (coeff_power_two_eq_mul q F R S W hq hF hR hW_red).eqSymm.eqTrans hLift.andE₂.andE₂.andE₁
  have hDerivU : Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F two W) U ≐ unit :=
    (mul_pair_congr q F R S
        (scalar_right_congr q F two
          ((coeff_power_one_of_red q F R S W hq hF hR hW_red).eqSymm.eqTrans
            (coeff_power_congr q F R S (.eqRefl W) (pred_succ one).eqSymm)))
        (.eqRefl U)).eqTrans
      hLift.andE₂.andE₂.andE₂.andE₁
  exact .andI hW_red (.andI hU_red (.andI hWW (.andI hDerivU hLift.andE₂.andE₂.andE₂.andE₂)))

end RootsOfUnityAndUniformizer

end LeanProofs.IPRA.Algebra.FiniteSeries
