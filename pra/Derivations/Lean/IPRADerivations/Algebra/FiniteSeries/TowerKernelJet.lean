import IPRADerivations.Algebra.FiniteSeries.TowerKernelLift
import IPRADerivations.Algebra.FiniteSeries.TowerDifference
import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction

/-! # The kernel lift of the tower packet for pairs and for jets

`tower_kernel_row`: two elements `x`, `y` of the tower packet
`𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)` with the same residue in `k[X]/(X^I)` differ
by a multiple of `X^I`,

  `x = y + X^I · e`,

with `e` the cofactor of `tower_kernel_lift` at `x − y`.

`tower_kernel_jet`: two jets over `𝒜′` with the same residue jet differ by
`X^I` times the jet `towerCofactorJet`, whose entries are these cofactors. This
is the statement for jets that `kernel_jet` gives when the residue field has
degree one. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (quotientVector subst_quotientVector)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot weighted_root_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open MonicCoefficients (monic_unit_action)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

/-! ## Substitution lemmas -/

ipra_subst lowPower [subst_towerEval, subst_basis, subst_scalarImage, subst_scalarPow]
ipra_subst substitutionVector [subst_coeffAdd, subst_coeffScale, subst_lowPower]
ipra_subst scalarQuotient [subst_constantCoordinates, subst_polyDivQ, subst_weightedRoot, subst_scalarImage,
  subst_polyTrunc]
ipra_subst scalarRemainder [subst_constantCoordinates, subst_polyDivR, subst_weightedRoot, subst_scalarImage,
  subst_polyTrunc]
ipra_subst residueCofactor [subst_quotientVector, subst_scalarVector, subst_scalarRemainder]
ipra_subst towerCofactor [subst_coeffAdd, subst_packedEval, subst_basis, subst_scalarQuotient, subst_scalarPow,
  subst_coeffMul, subst_coeffPower, subst_residueCofactor]

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Sums without normalization hypotheses -/

omit [ModularCoefficients] [MonicCoefficients] in
/-- Addition does not see the normalization of its first argument. -/
theorem coeff_add_one_scaled (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffScale q F one A) B ≐ coeffAdd q F A B := by
  simp only [CoordinateCoefficients.coordinate_add, CoordinateCoefficients.coordinate_scale]
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_sumVector,subst_scalarVector]
  have hM := Common.pos_of_one_le hq
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  exact rem_add_congr hM
    ((congrAp2 remF (scalar_vector_at _ _ _ _ _ hl) (.eqRefl _)).eqTrans
      ((Division.rem_idempotent hM).eqTrans (congrAp2 remF (one_mul _) (.eqRefl _))))
    (.eqRefl _)

omit [ModularCoefficients] [MonicCoefficients] in
/-- `0 + A` is the normalization of `A`. -/
theorem coeff_zero_add_any (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffZero q F) A ≐ coeffScale q F one A :=
  (add_comm_vec q F _ A).eqTrans ((coeff_add_one_scaled q F A _ hq).eqSymm.eqTrans
    ((add_comm_vec q F _ _).eqTrans (zero_scalar q F one A hq)))

omit [MonicCoefficients] in
/-- `A + (p − 1)A = 0`, with no normalization hypothesis on `A`. -/
theorem coeff_add_inverse_any (p F Z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] coeffAdd p F Z (coeffScale p F (pred p) Z) ≐ coeffZero p F := by
  have inv := coeff_add_inverse p F (coeffScale p F one Z) hp (coeff_scale_one_scale p F one Z hp)
  have sc : Γ ⊢[PRAAx] coeffScale p F (pred p) (coeffScale p F one Z) ≐ coeffScale p F (pred p) Z := by
    refine (scale_mul p F (pred p) one Z hp).eqTrans ?_
    ipra_rw [Common.mul_one_right] using [subst_coeffScale]
  exact (coeff_add_one_scaled p F Z _ hp).eqSymm.eqTrans ((sum_congr p F (.eqRefl _) sc.eqSymm).eqTrans inv)

/-- A coefficient homomorphism to a packet of modulus `p`, with `q − 1 ≡ p − 1`
modulo `p`, kills the difference of two elements with the same image. -/
theorem coeff_map_difference (f : PTm 2) (p q F R S G r T x A B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] lt r (pw p G))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p G r T x)
    (same : Γ ⊢[PRAAx] inst2 f A x ≐ inst2 f B x) :
    Γ ⊢[PRAAx] inst2 f (coeffAdd q F A (coeffScale q F (pred q) B)) x ≐ coeffZero p G := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posp := le_trans Common.one_le_two hp
  refine (coeff_map_add f q F R S p G r T x A _ hom).eqTrans ?_
  refine (sum_congr p G same
    (coeff_map_scale_of_hom f q F R S p G r T x (pred q) B hq hF hR hp hG hr hom)).eqTrans ?_
  refine (sum_congr p G (.eqRefl _)
    ((coeff_scale_rem p G (pred q) _ posp).eqTrans (scale_scalar_congr p G _ hpred))).eqTrans ?_
  exact coeff_add_inverse_any p G _ posp

variable [PackedMonicCoefficients]

/-! ## Pairs -/

/-- Two elements of the tower packet with the same residue differ by a multiple of `X^I`. -/
theorem tower_kernel_row (p q F G N A D I E a S T U0 V S₂ x y c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] le (succ a) N)
    (hAq : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N A) a)
    (topq : Γ ⊢[PRAAx] entry (scalarImage q F N A) a ≐ basis q F zero)
    (hAp : Γ ⊢[PRAAx] jetVanishAbove p G N (scalarImage p G N A) a)
    (topp : Γ ⊢[PRAAx] entry (scalarImage p G N A) a ≐ basis p G zero)
    (hA₂ : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N A) a)
    (inv : Γ ⊢[PRAAx] coeffMul q F
      (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (hc : Γ ⊢[PRAAx] c ≐ coeffAdd q F x (coeffScale q F (pred q) y))
    (same : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) x
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) ≐
        inst2 (composeBody projectBody packedEvalBody) y
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F))) :
    Γ ⊢[PRAAx] coeffScale q F one x ≐
      coeffAdd q F y
        (coeffMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
          (coeffPower q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
          (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (basis q F one) (succ a) A) I)
          (towerCofactor p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S S₂ N A a I E G V c)) := by
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  have hR := generator_relation_lt (Γ := Γ) q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hr := generator_relation_lt (Γ := Γ) p G (substitutionVector p G N A I (coeffZero p G)) posp
  have hom := tower_residue_hom p q F G N A D I E a S zero T U0 hp hq hd hpred hF hFD size hG hGI hIE hAp topp
  have hz := (congrInst2 (composeBody projectBody packedEvalBody) hc (.eqRefl _)).eqTrans
    (coeff_map_difference (composeBody projectBody packedEvalBody) p q F _ S G _ T _ x y hp hq hpred hF1 hR hG1 hr hom same)
  have lift := tower_kernel_lift p q F G N A D I E a S T U0 V S₂ c hp hq hd hpred hF hFD size hG hGI hIE haN
    hAq topq hAp topp hA₂ inv hz
  have redc : Γ ⊢[PRAAx] coeffScale q F one c ≐
      coeffAdd q F (coeffScale q F one x) (coeffScale q F (pred q) y) :=
    (scalar_right_congr q F one hc).eqTrans ((scalar_sum_vec q F one x _ posq).eqTrans
      (sum_congr q F (.eqRefl _) (coeff_scale_one_scale q F (pred q) y posq)))
  have Weq := lift.eqSymm.eqTrans redc
  refine Prf.eqSymm ?_
  refine (sum_congr q F (.eqRefl y) (Weq.eqTrans (add_comm_vec q F _ _))).eqTrans ?_
  refine (add_assoc_vec q F y _ _ posq).eqSymm.eqTrans ?_
  refine (sum_congr q F (coeff_add_inverse_any q F y posq) (.eqRefl _)).eqTrans ?_
  exact coeff_zero_add_of_red q F _ posq (coeff_scale_one_scale q F one x posq)

/-! ## Jets -/

/-- The parameters of the cofactor, packed for a jet body. -/
def towerCofactorData (p q F R S S₂ N A a I E G V : PTm n) :=
  pairT (pairT (pairT p q) (pairT F R))
    (pairT (pairT (pairT S S₂) (pairT N A)) (pairT (pairT a I) (pairT E (pairT G V))))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst towerCofactorData

/-- The cofactor as a function of the element, with packed parameters. -/
def towerCofactorBody : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  towerCofactor (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) (sndT (sndT v))
    (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (fstT (sndT (sndT w))) (sndT (sndT (sndT w))) (var 0)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
theorem tower_cofactor_body (p q F R S S₂ N A a I E G V c : PTm n) :
    Γ ⊢[PRAAx] inst2 towerCofactorBody c (towerCofactorData p q F R S S₂ N A a I E G V) ≐
      towerCofactor p q F R S S₂ N A a I E G V c := by
  ipra_eval [towerCofactorBody,towerCofactorData,subst_towerCofactor]

/-- The jet of cofactors of the entrywise differences of two jets. -/
def towerCofactorJet (p q F R S S₂ N A a I E G V M P Q : PTm n) :=
  jetMap towerCofactorBody M (towerCofactorData p q F R S S₂ N A a I E G V) (towerDifference q F M P Q)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst towerCofactorJet [subst_jetMap,subst_towerCofactorData,subst_towerDifference]

/-- Two jets over the tower packet with the same residue jet differ by `X^I` times
the jet of cofactors. -/
theorem tower_kernel_jet (p q F G N A D I E a S T U0 V S₂ M P Q : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] le (succ a) N)
    (hAq : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N A) a)
    (topq : Γ ⊢[PRAAx] entry (scalarImage q F N A) a ≐ basis q F zero)
    (hAp : Γ ⊢[PRAAx] jetVanishAbove p G N (scalarImage p G N A) a)
    (topp : Γ ⊢[PRAAx] entry (scalarImage p G N A) a ≐ basis p G zero)
    (hA₂ : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N A) a)
    (inv : Γ ⊢[PRAAx] coeffMul q F
      (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) M
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) P ≐
        jetMap (composeBody projectBody packedEvalBody) M
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) Q) :
    Γ ⊢[PRAAx] jetAdd q F M (jetZero q F M) P ≐
      jetAdd q F M Q
        (jetAct q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S M
          (coeffPower q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
          (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (basis q F one) (succ a) A) I)
          (towerCofactorJet p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S S₂ N A a I E G V M P Q)) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hj] with [hp,hq,hd,hpred,hF,hFD,size,hG,hGI,hIE,haN,hAq,topq,hAp,topp,hA₂,inv,same] using
    [subst_jetAdd,subst_jetZero,subst_jetAct,subst_coeffPower,subst_packedEval,subst_basis,
     subst_generatorRelation,subst_substitutionVector,subst_coeffScale,subst_towerCofactorJet,
     subst_jetVanishAbove,subst_scalarImage,subst_entry,subst_polyMonic,subst_weightedRoot,
     subst_coeffMul,subst_coeffUnit,subst_coeffZero,subst_inst2,subst_packedEvalData,subst_jetMap,dvd,pw]
  ipra_scope j sh Δ shifting [p,q,F,G,N,A,D,I,E,a,S,T,U0,V,S₂,M,P,Q]
  have posq := le_trans Common.one_le_two hq
  have sameRow := (jet_map_at _ M' _ P' j hj).eqSymm.eqTrans
    ((entry_congr same (.eqRefl j)).eqTrans (jet_map_at _ M' _ Q' j hj))
  have hc : Δ ⊢[PRAAx] entry (towerDifference q' F' M' P' Q') j ≐
      coeffAdd q' F' (entry P' j) (coeffScale q' F' (pred q') (entry Q' j)) :=
    (jet_add_at q' F' M' P' (jetScale q' F' M' (pred q') Q') j hj).eqTrans
      (sum_congr q' F' (.eqRefl _) (jet_scale_at q' F' M' (pred q') Q' j hj))
  have row := tower_kernel_row p' q' F' G' N' A' D' I' E' a' S' T' U0' V' S₂' (entry P' j) (entry Q' j)
    (entry (towerDifference q' F' M' P' Q') j)
    hp hq hd hpred hF hFD size hG hGI hIE haN hAq topq hAp topp hA₂ inv hc sameRow
  refine (jet_add_at _ _ _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hj).eqSymm)
  refine (sum_congr _ _ (jet_zero_at _ _ _ _ hj) (.eqRefl _)).eqTrans ?_
  refine (coeff_zero_add_any q' F' (entry P' j) posq).eqTrans (row.eqTrans ?_)
  refine sum_congr _ _ (.eqRefl _) (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hj).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _)
    ((jet_map_at towerCofactorBody M' _ _ j hj).eqTrans (tower_cofactor_body _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqSymm

/-- The jet statement, with `f₀` monic of degree `a` as a sequence of numbers modulo `q`. -/
theorem tower_kernel_jet_monic (p q F G N A D I E a S T U0 V S₂ M P Q : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (inv : Γ ⊢[PRAAx] coeffMul q F
      (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) M
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) P ≐
        jetMap (composeBody projectBody packedEvalBody) M
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) Q) :
    Γ ⊢[PRAAx] jetAdd q F M (jetZero q F M) P ≐
      jetAdd q F M Q
        (jetAct q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S M
          (coeffPower q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
          (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (basis q F one) (succ a) A) I)
          (towerCofactorJet p q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S S₂ N A a I E G V M P Q)) := by
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have self : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hR := generator_relation_lt (Γ := Γ) q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hr := generator_relation_lt (Γ := Γ) p G (substitutionVector p G N A I (coeffZero p G)) posp
  have hR₂ : Γ ⊢[PRAAx] lt (weightedRoot q zero zero) (pw q two) := weighted_root_lt q zero two zero posq h12
  exact tower_kernel_jet p q F G N A D I E a S T U0 V S₂ M P Q hp hq hd hpred hF hFD size hG hGI hIE haN
    (scalar_image_vanish q q F N A a posq posq self high)
    (scalar_image_top q q F _ S N A a hq posq self hF1 hR haN lead)
    (scalar_image_vanish p q G N A a posp posq hd high)
    (scalar_image_top p q G _ T N A a hp posq hd hG1 hr haN lead)
    (scalar_image_monic q q two (weightedRoot q zero zero) S₂ N A a hq posq self h12 hR₂ haN lead high)
    inv same

#print axioms coeff_add_one_scaled
#print axioms coeff_add_inverse_any
#print axioms coeff_map_difference
#print axioms tower_kernel_row
#print axioms tower_kernel_jet
#print axioms tower_kernel_jet_monic

end LeanProofs.IPRA.Algebra.FiniteSeries
