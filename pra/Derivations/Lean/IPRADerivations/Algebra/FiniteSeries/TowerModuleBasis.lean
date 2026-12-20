import IPRADerivations.Algebra.FiniteSeries.TowerRingIso
import IPRADerivations.Algebra.FiniteSeries.TowerResidue
import IPRADerivations.Algebra.FiniteSeries.TowerResidueSquare

/-! # Residue Compatibility and `E`-Module Retraction in the Tower Packet

This module proves residue compatibility and the explicit `E`-module retraction for the
tower quotient `𝒜' = (ℤ/q)[Y]/(f₀(Y)^D - p U₀)` (`q = p^k`, `F = D · a`, `X = f₀(Y)`)
over `E = (ℤ/q)[w]/(f₀)`. Using the commutative square from `TowerResidueSquare`, we prove
- residue compatibility of `towerEDigits` at truncation `1 ≤ I ≤ D`
  (`tower_e_digits_residue`) and multiplicative residue homomorphism
  (`tower_base_residue_hom`, `tower_e_digits_residue_mul`),
- the general-`k` `E`-module retraction `towerBaseRetract` (`tower_base_retraction`).

All definitions and proofs live in `Algebra/FiniteSeries` outside `GRH/` with zero `GRH` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded
  packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt project_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open MonicCoefficients (monic_unit_action monic_eval_self monic_eval_hom generator_vector)

section ResidueAndRetraction

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem all_entry_eq_at (D A B t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0)))
    (ht : Γ ⊢[PRAAx] lt t D) :
    Γ ⊢[PRAAx] entry A t ≐ entry B t := by
  have h' := Prf.allE t h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h'
  exact h'.impE ht

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem all_entry_scale_at (q a D A B t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift A) (var 0) ≐ coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B) (var 0))))
    (ht : Γ ⊢[PRAAx] lt t D) :
    Γ ⊢[PRAAx] entry A t ≐ coeffScale q a one (entry B t) := by
  have h' := Prf.allE t h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_coeffScale, subst_entry,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at h'
  exact h'.impE ht

/-- Residue compatibility of the `E`-basis expansion at arbitrary truncation `1 ≤ I ≤ D`
(`I + E ≐ D`): `ρ_I(c)` equals the `I`-truncated evaluation `∑_{j<I} B_j(wI) · z_bar^j` in
`𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` whenever `ρ_I(W) = wI`. -/
theorem tower_e_digits_residue (p k F G N A D I E a S S₂ T U0 Y X W C wI c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG2 : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F
      (generatorRelation (pw p k) F (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
      S Y (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F Y
      (coeffMul (pw p k) F
        (generatorRelation (pw p k) F (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
        S X C))
    (root :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0)
    (hw :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) W xI ≐ wI) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    let zI := packedEval p G rI T (basis p G one) (succ a) A
    let d := towerEDigits q F R S Y X C N A D a S₂ U0 p c k
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) c xI ≐
      towerEval p G rI T zI I (towerEImages p G rI T wI a I d) := by
  intro q R rI xI zI d
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q := dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hrI : Γ ⊢[PRAAx] lt rI (pw p G) := generator_relation_lt p G _ posp
  have leadq : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have hD : Γ ⊢[PRAAx] le one D := le_trans hI (le_congr (.eqRefl I) hIE (le_add_right I E))
  have data := tower_residue_parameter p q F G N A D I E a S T U0
    hp hq hd hF hFD size hG hGI hIE haN leadq high
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G rI T xI := data.andE₁
  have gen : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (basis q F one) xI ≐ basis p G one :=
    data.andE₂.andE₁
  have nil : Γ ⊢[PRAAx] coeffPower p G rI T zI I ≐ coeffZero p G := data.andE₂.andE₂
  have hz_img : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) X xI ≐ zI :=
    (congrInst2 _ (hX.eqTrans (packed_eval_point_congr q F R S (succ a) A hY)) (.eqRefl xI)).eqTrans
      ((coeff_map_packed_eval _ q F R S p G rI T xI (basis q F one) (succ a) A posq posp hom).eqTrans
        (packed_eval_point_congr p G rI T (succ a) A gen))
  have hexp := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C c hq hF hR hD hFD size hG2 hX hY hW root
  have h_phi_scale : Γ ⊢[PRAAx]
      inst2 (composeBody projectBody packedEvalBody) c xI ≐
      inst2 (composeBody projectBody packedEvalBody) (coeffScale q F one c) xI := by
    refine (compose_body projectBody packedEvalBody c (pairT p F) _).eqTrans ?_
    refine (congrInst2 packedEvalBody ((project_body p F c).eqTrans ?_) (.eqRefl _)).eqTrans
      (compose_body projectBody packedEvalBody (coeffScale q F one c) (pairT p F) _).eqSymm
    refine Prf.eqTrans ?_ (project_body p F (coeffScale q F one c)).eqSymm
    refine packed_vectors_eq_of_entries F _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
    ipra_enter [hi] with [posp, posq, hd] using [subst_scalarVector, subst_coeffScale, subst_entry]
    ipra_scope i sh Δ shifting [p, q, F, c]
    have hrem : Δ ⊢[PRAAx] rem (one * entry (coeffScale q' F' one c') i) p' ≐ rem (one * entry c' i) p' := by
      have hes : Δ ⊢[PRAAx] entry (coeffScale q' F' one c') i ≐ rem (one * entry c' i) q' := by
        rw [CoordinateCoefficients.coordinate_scale]
        exact scalar_vector_at q' F' one c' i hi
      refine (congrAp2 remF (congrMul (.eqRefl one) hes) (.eqRefl p')).eqTrans ?_
      refine (congrAp2 remF (one_mul _) (.eqRefl p')).eqTrans ?_
      exact remdvd (Common.pos_of_one_le posp) (Common.pos_of_one_le posq) hd
    exact (scalar_vector_at p' F' one c' i hi).eqTrans
      (hrem.eqSymm.eqTrans (scalar_vector_at p' F' one (coeffScale q' F' one c') i hi).eqSymm)
  have him := tower_e_image_residue p q F R S G rI T xI W a D d wI posq posp hom hw
  have hmap_ev := (congrInst2 _ hexp.eqSymm (.eqRefl xI)).eqTrans
    ((coeff_map_tower_eval _ q F R S p G rI T xI X D (towerEImages q F R S W a D d) hom).eqTrans
      (tower_eval_congr p G rI T hz_img (.eqRefl D) him))
  have hsplit : Γ ⊢[PRAAx]
      towerEval p G rI T zI D (towerEImages p G rI T wI a D d) ≐
      coeffAdd p G (towerEval p G rI T zI I (towerEImages p G rI T wI a D d))
        (coeffMul p G rI T (coeffPower p G rI T zI I)
          (towerTail p G rI T zI I E (towerEImages p G rI T wI a D d))) :=
    (tower_eval_congr p G rI T (.eqRefl zI) hIE.eqSymm (.eqRefl _)).eqTrans
      (tower_eval_split p G rI T zI I E (towerEImages p G rI T wI a D d) hp hG1 hrI)
  have hpref_red : Γ ⊢[PRAAx] coeffScale p G one (towerEval p G rI T zI I (towerEImages p G rI T wI a D d)) ≐
      towerEval p G rI T zI I (towerEImages p G rI T wI a D d) := by
    unfold towerEval towerTail
    refine fold_scale towerBody towerBody p G one I _ _ posp ?_
    ipra_enter [_hj] with [posp] using [subst_crossData]
    exact (scalar_right_congr _ _ _ (tower_summand _ _ _ _ _ _ _)).eqTrans
      ((one_product _ _ _ _ _ _ posp).eqTrans (tower_summand _ _ _ _ _ _ _).eqSymm)
  have htail0 : Γ ⊢[PRAAx]
      coeffMul p G rI T (coeffPower p G rI T zI I)
        (towerTail p G rI T zI I E (towerEImages p G rI T wI a D d)) ≐
      coeffZero p G :=
    (mul_pair_congr p G rI T nil (.eqRefl _)).eqTrans (empty_left_product p G rI T _)
  have hclip : Γ ⊢[PRAAx]
      towerEval p G rI T zI I (towerEImages p G rI T wI a D d) ≐
      towerEval p G rI T zI I (towerEImages p G rI T wI a I d) := by
    unfold towerEval towerTail
    refine fold_congr _ _ p G I _ _ ?_
    ipra_enter [hj] with [hIE] using [subst_crossData, subst_towerEImages]
    ipra_scope j sh Δ shifting [p, G, rI, T, zI, wI, a, I, E, D, d]
    have hjD : Δ ⊢[PRAAx] lt j D' :=
      lt_of_lt_of_le hj (le_congr (.eqRefl I') hIE (le_add_right I' E'))
    exact (tower_summand p' G' rI' T' zI' _ j).eqTrans
      ((mul_pair_congr p' G' rI' T' (.eqRefl _)
        ((tower_e_images_at p' G' rI' T' wI' a' D' d' j hjD).eqTrans
          (tower_e_images_at p' G' rI' T' wI' a' I' d' j hj).eqSymm)).eqTrans
        (tower_summand p' G' rI' T' zI' _ j).eqSymm)
  exact h_phi_scale.eqTrans (hmap_ev.eqTrans (hsplit.eqTrans
    ((sum_congr p G (.eqRefl _) htail0).eqTrans
      ((coeff_add_zero_of_red p G _ posp hpref_red).eqTrans hclip))))

/-- Base residue homomorphism `composeBody projectBody packedEvalBody : E → k` from
`E = (ℤ/q)[w]/(f₀)` to `k = (ℤ/p)[ȳ]/(f₀)` when `p ∣ q`. -/
theorem tower_base_residue_hom (p q a N A S0 T0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le a N) :
    let R0 := generatorRelation q a (residueVector q a A)
    let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
    let x1 := pairT (pairT p a) (packedEvalData p a r1 T0 (basis p a one) a)
    Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q a R0 S0 p a r1 T0 x1 := by
  intro R0 r1 x1
  let R0' := residueRelation q p a R0
  let y1 := basis p a one
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  have ha1 := le_trans Common.one_le_two ha
  have hR0 : Γ ⊢[PRAAx] lt R0 (pw q a) := generator_relation_lt q a _ posq
  have hR0' : Γ ⊢[PRAAx] lt R0' (pw p a) := residue_relation_lt q p a R0 posp
  have hr1 : Γ ⊢[PRAAx] lt r1 (pw p a) := generator_relation_lt p a _ posp
  have hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := pred_rem_of_dvd p q posp posq hd
  have red := PackedMonicCoefficients.full_hom q p a R0 S0 zero hq hp hd ha1 hR0
  have gen : Γ ⊢[PRAAx] inst2 projectBody (basis q a one) (pairT p a) ≐ y1 :=
    (project_body p a _).eqTrans (project_basis p q a a one hp hq (le_refl a))
  have gvq := generator_vector q a S0 (residueVector q a A) hq ha
  have vec : Γ ⊢[PRAAx] coeffPower p a R0' zero y1 a ≐
      scalarVector p a one (coeffScale q a one (residueVector q a A)) :=
    (coeff_power_congr p a R0' zero gen.eqSymm (.eqRefl a)).eqTrans
      ((coeff_map_power projectBody q a R0 S0 p a R0' zero (pairT p a) (basis q a one) a red).eqSymm.eqTrans
        ((congrInst2 projectBody gvq (.eqRefl _)).eqTrans (project_body p a _)))
  have hres_eval : Γ ⊢[PRAAx] packedEval p a r1 T0 y1 a (coeffScale q a one (residueVector q a A)) ≐
      packedEval p a r1 T0 y1 a (residueVector p a A) := by
    rw [CoordinateCoefficients.coordinate_scale]
    unfold residueVector
    refine packed_eval_entries p a r1 T0 y1 a _ _ posp ?_
    ipra_enter [hi] with [hp, hq, hd, hpred] using [subst_scalarVector]
    ipra_scope i sh Δ shifting [p, q, a, A]
    have h1 := Common.pos_of_two_le hp
    have h2 := Common.pos_of_two_le hq
    have hpq : Δ ⊢[PRAAx] rem (pred q') p' ≐ rem (pred p') p' :=
      hpred.eqTrans (Division.div_mod_of_lt h1 (Common.pred_lt h1)).andE₂.eqSymm
    have houter : Δ ⊢[PRAAx]
        rem (entry (scalarVector q' a' one (scalarVector q' a' (pred q') A')) i) p' ≐
        rem (entry (scalarVector q' a' (pred q') A') i) p' :=
      (congrAp2 remF (scalar_vector_at q' a' one _ i hi) (.eqRefl p')).eqTrans
        ((remdvd h1 h2 hd).eqTrans (congrAp2 remF (one_mul _) (.eqRefl p')))
    have hinner : Δ ⊢[PRAAx]
        rem (entry (scalarVector q' a' (pred q') A') i) p' ≐
        rem (pred p' * entry A' i) p' :=
      (congrAp2 remF (scalar_vector_at q' a' (pred q') A' i hi) (.eqRefl p')).eqTrans
        ((remdvd h1 h2 hd).eqTrans (rem_mul_congr2 h1 hpq (.eqRefl _)))
    have hrhs : Δ ⊢[PRAAx]
        rem (entry (scalarVector p' a' (pred p') A') i) p' ≐
        rem (pred p' * entry A' i) p' :=
      (congrAp2 remF (scalar_vector_at p' a' (pred p') A' i hi) (.eqRefl p')).eqTrans
        (Division.rem_idempotent h1)
    exact houter.eqTrans (hinner.eqTrans hrhs.eqSymm)
  have gvp := generator_vector p a T0 (substitutionVector p a N A one (coeffZero p a)) hp ha
  have hred_sub : Γ ⊢[PRAAx]
      packedEval p a r1 T0 y1 a (coeffScale p a one (substitutionVector p a N A one (coeffZero p a))) ≐
      packedEval p a r1 T0 y1 a (substitutionVector p a N A one (coeffZero p a)) := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact (packed_eval_scalar_vector p a r1 T0 y1 a one _ posp).eqTrans
      (monic_eval_reduced p a r1 T0 y1 a _ posp)
  have root : Γ ⊢[PRAAx]
      packedEval p a r1 T0 y1 a (coeffPower p a R0' zero y1 a) ≐ coeffPower p a r1 T0 y1 a := by
    refine (monic_eval_congr p a r1 T0 y1 a vec).eqTrans ?_
    refine (packed_eval_scalar_vector p a r1 T0 y1 a one _ posp).eqTrans ?_
    refine (monic_eval_reduced p a r1 T0 y1 a _ posp).eqTrans ?_
    refine hres_eval.eqTrans ?_
    refine (monic_eval_congr p a r1 T0 y1 a (substitutionVector_one_eq_residueVector p a N A hp ha haN)).eqSymm.eqTrans ?_
    refine hred_sub.eqSymm.eqTrans ?_
    refine (monic_eval_congr p a r1 T0 y1 a gvp.eqSymm).eqTrans ?_
    exact (monic_eval_self p a r1 T0 (coeffPower p a r1 T0 y1 a) hp ha hr1).eqTrans
      (one_scaled_power p a r1 T0 y1 a posp ha1)
  have ev := monic_eval_hom p a R0' zero a r1 T0 y1 hp ha hR0' ha1 hr1 root
  exact coeff_hom_comp projectBody packedEvalBody q a R0 S0 p a R0' zero p a r1 T0 (pairT p a)
    (packedEvalData p a r1 T0 y1 a) red ev

/-- Residue homomorphism `composeBody projectBody packedEvalBody : E → k` maps
`towerMul q a R0 S0 p D uE B₁ B₂` to `jetMul p a r1 T0 D (towerResidue ...) (towerResidue ...)`. -/
theorem tower_e_digits_residue_mul (p k N A D a S0 T0 uE B₁ B₂ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N) :
    let q := pw p k
    let R0 := generatorRelation q a (residueVector q a A)
    let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
    let x1 := pairT (pairT p a) (packedEvalData p a r1 T0 (basis p a one) a)
    let φ := composeBody projectBody packedEvalBody
    Γ ⊢[PRAAx] towerResidue φ D x1 (towerMul q a R0 S0 p D uE B₁ B₂) ≐
      jetMul p a r1 T0 D (towerResidue φ D x1 B₁) (towerResidue φ D x1 B₂) := by
  intro q R0 r1 x1 φ
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q := dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hom := tower_base_residue_hom p q a N A S0 T0 hp hq hd ha (le_of_lt haN)
  exact tower_residue_mul φ q a R0 S0 p a r1 T0 x1 D D uE B₁ B₂ posq posp (le_refl D) hom

omit [PackedMonicCoefficients] in
/-- General-`k` base retraction `𝒜' → E`: extracts the `0`-th `E`-basis coordinate of `c`. -/
def towerBaseRetract (q F R S Y X C N A D a S₂ U0 p c k : PTm n) : PTm n :=
  entry (towerEDigits q F R S Y X C N A D a S₂ U0 p c k) zero
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst towerBaseRetract [subst_entry, subst_towerEDigits]

private def constBasisBody : PTm 2 :=
  select (sg (var 0)) (fstT (var 1)) (sndT (var 1))

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private def constBasisSeq (q a D e : PTm n) : PTm n :=
  sequence constBasisBody D (pairT e (coeffZero q a))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst constBasisSeq [subst_sequence, subst_coeffZero]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem const_basis_zero (q a D e : PTm n) (hD : Γ ⊢[PRAAx] lt zero D) :
    Γ ⊢[PRAAx] entry (constBasisSeq q a D e) zero ≐ e := by
  refine (sequence_decode constBasisBody hD).eqTrans ?_
  ipra_eval [constBasisBody, subst_select]
  exact select_zero _ _ _ sg_zero

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem const_basis_succ (q a D e m : PTm n) (hm : Γ ⊢[PRAAx] lt (succ m) D) :
    Γ ⊢[PRAAx] entry (constBasisSeq q a D e) (succ m) ≐ coeffZero q a := by
  refine (sequence_decode constBasisBody hm).eqTrans ?_
  ipra_eval [constBasisBody, subst_select, subst_coeffZero]
  exact select_one _ _ _ (sg_succ m)

/-- Complete `E`-module retraction theorem at arbitrary modulus `q = p^k`:
`towerBaseRetract` is a left inverse to `ι(e) = packedEval q F R S W a e` (`1`), is additive (`2`),
`ℤ/q`-linear (`3`), `E`-linear (`4`), and extracts the `0`-th `E`-coordinate of any `towerEEval B` (`5`). -/
theorem tower_base_retraction (p k F N A D a R S R0 S0 S₂ T U0 Y X W C e c c₁ c₂ s B : PTm n)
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
    let ret := towerBaseRetract q F R S Y X C N A D a S₂ U0 p
    (Γ ⊢[PRAAx] ret (packedEval q F R S W a e) k ≐ coeffScale q a one e) ∧
    (Γ ⊢[PRAAx] ret (coeffAdd q F c₁ c₂) k ≐ coeffAdd q a (ret c₁ k) (ret c₂ k)) ∧
    (Γ ⊢[PRAAx] ret (coeffScale q F s c) k ≐ coeffScale q a s (ret c k)) ∧
    (Γ ⊢[PRAAx] ret (coeffMul q F R S (packedEval q F R S W a e) c) k ≐
      coeffMul q a R0 S0 e (ret c k)) ∧
    (Γ ⊢[PRAAx] ret (towerEEval q F R S W X a D B) k ≐ coeffScale q a one (entry B zero)) := by
  intro q ret
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR' : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR.eqSymm (.eqRefl _) hR₀
  have h0D : Γ ⊢[PRAAx] lt zero D := lt_of_lt_of_le (le_refl one) hD
  have hD_1 : Γ ⊢[PRAAx] one + pred D ≐ D :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred D ≐ succ (pred D)).eqTrans (Common.pos_of_one_le hD).eqSymm
  let cb := constBasisSeq q a D e
  have hev_cb : Γ ⊢[PRAAx] towerEEval q F R S W X a D cb ≐ packedEval q F R S W a e := by
    let rows := towerEImages q F R S W a D cb
    have hsplit : Γ ⊢[PRAAx] towerEval q F R S X D rows ≐
        coeffAdd q F (towerEval q F R S X one rows)
          (coeffMul q F R S (coeffPower q F R S X one) (towerTail q F R S X one (pred D) rows)) :=
      (tower_eval_congr q F R S (.eqRefl X) hD_1.eqSymm (.eqRefl rows)).eqTrans
        (tower_eval_split q F R S X one (pred D) rows hq hF1 hR')
    have hhead : Γ ⊢[PRAAx] towerEval q F R S X one rows ≐ packedEval q F R S W a e := by
      have hp1 := tower_e_prefix_succ q F R S W X a D zero cb h0D
      have h0 : Γ ⊢[PRAAx] towerEval q F R S X zero rows ≐ coeffZero q F :=
        tower_eval_zero q F R S X rows
      have hred_e := monic_eval_reduced q F R S W a e posq
      have hterm0 : Γ ⊢[PRAAx]
          coeffMul q F R S (coeffPower q F R S X zero) (packedEval q F R S W a (entry cb zero)) ≐
          packedEval q F R S W a e :=
        (mul_pair_congr q F R S (coeff_power_zero q F R S X)
          (monic_eval_congr q F R S W a (const_basis_zero q a D e h0D))).eqTrans
          ((monic_unit_action q F R S (packedEval q F R S W a e) hq hF1 hR').eqTrans hred_e)
      exact hp1.eqTrans ((sum_congr q F h0 hterm0).eqTrans
        ((add_comm_vec q F (coeffZero q F) (packedEval q F R S W a e)).eqTrans
          (coeff_add_zero_of_red q F (packedEval q F R S W a e) posq hred_e)))
    have htail0 : Γ ⊢[PRAAx] towerTail q F R S X one (pred D) rows ≐ coeffZero q F := by
      dsimp only [rows, cb]
      unfold towerTail
      refine fold_zero towerBody q F (pred D)
        (crossData q F R S X (towerEImages q F R S W a D (constBasisSeq q a D e)) one) ?_
      ipra_enter [hj] with [posq, hD_1]
        using [subst_crossData, subst_towerEImages, subst_constBasisSeq, subst_coeffZero, subst_packedEvalData]
      ipra_scope j sh Δ shifting [q, F, R, S, W, X, a, D, e]
      let cb' := constBasisSeq q' a' D' e'
      let rows' := towerEImages q' F' R' S' W' a' D' cb'
      have h1j : Δ ⊢[PRAAx] one + j ≐ succ j := by ipra_ring
      have hsjD : Δ ⊢[PRAAx] lt (succ j) D' :=
        le_congr (by ipra_ring : Δ ⊢[PRAAx] one + succ j ≐ succ (succ j)) hD_1 (add_le_add_left one hj)
      have hrow0 : Δ ⊢[PRAAx] entry rows' (one + j) ≐ coeffZero q' F' :=
        (entry_congr (.eqRefl rows') h1j).eqTrans
          ((tower_e_images_at q' F' R' S' W' a' D' cb' (succ j) hsjD).eqTrans
            ((monic_eval_congr q' F' R' S' W' a' (const_basis_succ q' a' D' e' j hsjD)).eqTrans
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
  have h5_all := tower_e_digits_eval p k F N A D a R S S₂ T U0 Y X W C B
    hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root
  have h5 : Γ ⊢[PRAAx] ret (towerEEval q F R S W X a D B) k ≐ coeffScale q a one (entry B zero) :=
    all_entry_scale_at q a D _ B zero h5_all h0D
  have h1 : Γ ⊢[PRAAx] ret (packedEval q F R S W a e) k ≐ coeffScale q a one e := by
    have h5_cb := tower_e_digits_eval p k F N A D a R S S₂ T U0 Y X W C cb
      hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root
    have hdig_cb : Γ ⊢[PRAAx] ret (towerEEval q F R S W X a D cb) k ≐ coeffScale q a one (entry cb zero) :=
      all_entry_scale_at q a D _ cb zero h5_cb h0D
    have hcongr : Γ ⊢[PRAAx] ret (packedEval q F R S W a e) k ≐ ret (towerEEval q F R S W X a D cb) k := by
      dsimp only [ret]
      unfold towerBaseRetract
      refine entry_congr ?_ (.eqRefl zero)
      ipra_rw [hev_cb.eqSymm] using [subst_towerEDigits]
    exact hcongr.eqTrans (hdig_cb.eqTrans (scalar_right_congr q a one (const_basis_zero q a D e h0D)))
  have hadd_all := tower_e_digits_add p k F N A D a R S S₂ T U0 Y X W C c₁ c₂
    hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root
  have h2 : Γ ⊢[PRAAx] ret (coeffAdd q F c₁ c₂) k ≐ coeffAdd q a (ret c₁ k) (ret c₂ k) :=
    (all_entry_eq_at D _ _ zero hadd_all h0D).eqTrans (jet_add_at q a D _ _ zero h0D)
  have hsc_all := tower_e_digits_scale p k F N A D a R S S₂ T U0 Y X W C s c
    hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root
  have h3 : Γ ⊢[PRAAx] ret (coeffScale q F s c) k ≐ coeffScale q a s (ret c k) :=
    (all_entry_eq_at D _ _ zero hsc_all h0D).eqTrans (jet_scale_at q a D s _ zero h0D)
  have hact_all := tower_e_digits_act p k F N A D a R S R0 S0 S₂ T U0 Y X W C e c
    hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root hom
  have h4 : Γ ⊢[PRAAx] ret (coeffMul q F R S (packedEval q F R S W a e) c) k ≐
      coeffMul q a R0 S0 e (ret c k) :=
    (all_entry_eq_at D _ _ zero hact_all h0D).eqTrans (jet_act_at q a R0 S0 D e _ zero h0D)
  exact ⟨h1, h2, h3, h4, h5⟩

end ResidueAndRetraction

#print axioms tower_e_digits_residue
#print axioms tower_base_residue_hom
#print axioms tower_e_digits_residue_mul
#print axioms tower_base_retraction

end LeanProofs.IPRA.Algebra.FiniteSeries
