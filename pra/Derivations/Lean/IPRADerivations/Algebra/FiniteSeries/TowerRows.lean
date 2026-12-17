import IPRADerivations.Algebra.FiniteSeries.ScalarAdicExpansion
import IPRADerivations.Algebra.FiniteSeries.TowerResidueExact

/-! # The residue map of the tower packet on rows

By `packet_adic_rows` an element `c` of the tower packet
`𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)` is `Σ_{j<D} X^j · d_j(Y)`, `X = f₀(Y)`, with
digits `d_j` that are sequences of numbers of length `a`.

`tower_residue_rows`: the residue of `c` in `(ℤ/p)[y]/(f₀(y)^I)` is

  `Σ_{j<I} f₀(y)^j · d_j(y)`,

the tower evaluation of the first `I` rows, each read modulo `p`
(`tower_residue_row_at`). So in the two-level array at address `i + a·j` the
residue map drops the rows `j ≥ I` and reduces the digits modulo `p`.

Two general lemmas: `coeff_map_tower_eval`, a coefficient homomorphism
commutes with a tower evaluation; `tower_eval_nilpotent`, a tower evaluation
at a point whose `I`-th power vanishes reads only the first `I` rows. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A coefficient homomorphism commutes with a tower evaluation. -/
theorem coeff_map_tower_eval (f : PTm 2) (Q D R S p I r s x X m A : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] inst2 f (towerEval Q D R S X m A) x ≐
      towerEval p I r s (inst2 f X x) m (jetMap f m x A) := by
  unfold towerEval towerTail
  refine coeff_map_sum f towerBody towerBody Q D R S p I r s x m _ _ hom ?_
  ipra_enter [hj] with [hom] using [subst_crossData,subst_inst2,subst_coeffHom,subst_jetMap]
  ipra_scope j sh Δ shifting [Q,D,R,S,p,I,r,s,x,X,m,A]
  refine (congrInst2 f (tower_body_at Q' D' R' S' X' A' zero j) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (tower_body_at p' I' r' s' (inst2 f X' x') (jetMap f m' x' A') zero j).eqSymm
  refine (coeff_map_mul f Q' D' R' S' p' I' r' s' x' _ _ hom).eqTrans ?_
  refine mul_pair_congr p' I' r' s' (coeff_map_power f Q' D' R' S' p' I' r' s' x' X' j hom) ?_
  exact (jet_map_at f m' x' A' (zero + j) (lt_congr (zero_add j).eqSymm (.eqRefl _) hj)).eqSymm

/-- A tower evaluation at a point whose `I`-th power vanishes reads only the first `I` rows. -/
theorem tower_eval_nilpotent (q F R S P I e B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (nil : Γ ⊢[PRAAx] coeffPower q F R S P I ≐ coeffZero q F) :
    Γ ⊢[PRAAx] towerEval q F R S P (I + e) B ≐ towerEval q F R S P I B := by
  have pos := le_trans Common.one_le_two hq
  have unit := tower_eval_unit q F R S P I B hq hF hR
  have red : Γ ⊢[PRAAx] coeffScale q F one (towerEval q F R S P I B) ≐ towerEval q F R S P I B :=
    (scalar_right_congr q F one unit.eqSymm).eqTrans ((one_product q F R S _ _ pos).eqTrans unit)
  refine (tower_eval_split q F R S P I e B hq hF hR).eqTrans ?_
  refine (sum_congr q F (.eqRefl _) ((mul_pair_congr q F R S nil (.eqRefl _)).eqTrans
    (Coefficients.empty_left_product q F R S _))).eqTrans ?_
  exact coeff_add_zero_of_red q F _ pos red

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- The residue of an element of the tower packet is the tower evaluation of its first `I`
rows, transported by the residue map. -/
theorem tower_residue_rows (p q F G N A D I E a S T U0 S₂ c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    let rows := adicRows q S₂ F R S (basis q F one) N A a c D
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (coeffScale q F one c) x ≐
      towerEval p G r T (packedEval p G r T (basis p G one) (succ a) A) I
        (jetMap (composeBody projectBody packedEvalBody) D x rows) := by
  intro R r x rows
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hG1 := le_trans Common.one_le_two hG
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hr : Γ ⊢[PRAAx] lt r (pw p G) := generator_relation_lt p G _ posp
  have hR₂ : Γ ⊢[PRAAx] lt (weightedRoot q zero zero) (pw q two) := weighted_root_lt q zero two zero posq h12
  have self : Γ ⊢[PRAAx] dvd q q :=
    LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_self' (Common.pos_of_one_le posq)
  have data := tower_residue_parameter p q F G N A D I E a S T U0
    hp hq hd hF hFD size hG hGI hIE haN lead high
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T x := data.andE₁
  have gen : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (basis q F one) x ≐ basis p G one :=
    data.andE₂.andE₁
  have hG₂ := scalar_image_monic q q two (weightedRoot q zero zero) S₂ N A a hq posq self h12 hR₂ haN lead high
  have hFDa : Γ ⊢[PRAAx] a * D ≐ F := (mul_comm a D).eqTrans hFD
  have hDN : Γ ⊢[PRAAx] lt (a * D) N :=
    lt_of_le_of_lt (le_congr hFDa.eqSymm (.eqRefl _) (le_succ_self F)) size
  have rowsEq := packet_adic_rows q S₂ F R S N A a c D hq hF hR hG₂ hFDa hDN
  have rX : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
      (packedEval q F R S (basis q F one) (succ a) A) x ≐ packedEval p G r T (basis p G one) (succ a) A :=
    (coeff_map_packed_eval _ q F R S p G r T x (basis q F one) (succ a) A posq posp hom).eqTrans
      (packed_eval_point_congr p G r T (succ a) A gen)
  refine (congrInst2 _ rowsEq (.eqRefl x)).eqTrans ?_
  refine (coeff_map_tower_eval _ q F R S p G r T x _ D rows hom).eqTrans ?_
  refine (tower_eval_congr p G r T rX hIE.eqSymm (.eqRefl _)).eqTrans ?_
  exact tower_eval_nilpotent p G r T _ I E _ hp hG1 hr data.andE₂.andE₂

/-- The row `j` of the residue is the digit `d_j` evaluated at the generator of the residue
packet, that is the digit read modulo `p`. -/
theorem tower_residue_row_at (p q F G N A D I E a S T U0 S₂ c j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (hj : Γ ⊢[PRAAx] lt j D) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    let rows := adicRows q S₂ F R S (basis q F one) N A a c D
    Γ ⊢[PRAAx] entry (jetMap (composeBody projectBody packedEvalBody) D x rows) j ≐
      packedEval p G r T (basis p G one) a (adicDigits q S₂ N A a c D j) := by
  intro R r x rows
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have data := tower_residue_parameter p q F G N A D I E a S T U0
    hp hq hd hF hFD size hG hGI hIE haN lead high
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T x := data.andE₁
  have gen : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (basis q F one) x ≐ basis p G one :=
    data.andE₂.andE₁
  refine (jet_map_at _ D x rows j hj).eqTrans ?_
  refine (congrInst2 _ (adic_rows_at q S₂ F R S (basis q F one) N A a c D j hj) (.eqRefl x)).eqTrans ?_
  exact (coeff_map_packed_eval _ q F R S p G r T x (basis q F one) a _ posq posp hom).eqTrans
    (packed_eval_point_congr p G r T a _ gen)

#print axioms coeff_map_tower_eval
#print axioms tower_eval_nilpotent
#print axioms tower_residue_rows
#print axioms tower_residue_row_at

end LeanProofs.IPRA.Algebra.FiniteSeries
