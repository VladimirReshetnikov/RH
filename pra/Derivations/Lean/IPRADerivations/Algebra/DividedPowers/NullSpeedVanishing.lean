import IPRADerivations.Algebra.DividedPowers.ProjectedSpeedSquare
import IPRADerivations.Algebra.FiniteSeries.SeedVanishing

/-! # The projected action of a multiplier that reduces to zero vanishes below `p`

Let a series `g` realize a multiplier `s` on the translated coordinate of the
curve, over a coefficient packet at precision `p^k`. Project the packet to
a packet of modulus `p` and width `I ≤ D` by the coordinate projection, a
coefficient homomorphism. The rows of the compositions of two realized
actions agree modulo `p` (`translated_commute`), hence in the projection
(`projected_width_commute`), and the projected series has no constant term
and linear row the projection of `s` (`projected_width_realization`).

If the projection of `s` is zero, the projected series has vanishing
constant and linear rows and commutes with the projected multiplication by
the primitive residue, so it vanishes below `p`
(`projected_null_speed_vanish`, by `seed_vanish_below_prime`).

This is the case of a uniformizer: in the weighted packet of the ramified
criterion the endomorphism `−b·X^(p−1)` projects to zero at width `p − 1`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (base_divides_power primitiveSeed subst_primitiveSeed primitive_seed_unit)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open Coefficients CoordinateCoefficients PackedMonicCoefficients MonicCoefficients
open TableRing (atLength)
open OrdinaryRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries sequence_congr_bounded)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [MonicCoefficients] [PackedMonicCoefficients] in
/-- Equal vectors have equal coordinate reductions. -/
theorem scalar_vector_one_congr (p I : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B := by
  have e := scalar_right_congr p I one h
  rw [coordinate_scale, coordinate_scale] at e
  exact e

omit [ModularCoefficients] [MonicCoefficients] [PackedMonicCoefficients] in
/-- The projection to a width `I ≤ D` factors through the projection to the width `D`. -/
theorem shrink_projection (p D I X : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hID : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] inst2 projectBody X (pairT p I) ≐
      scalarVector p I one (inst2 projectBody X (pairT p D)) :=
  (project_body p I X).eqTrans ((shrink_scalar p D I X hp hID).eqSymm.eqTrans
    (scalar_vector_one_congr p I (project_body p D X).eqSymm))

omit [ModularCoefficients] [MonicCoefficients] [PackedMonicCoefficients] in
/-- Elements with equal projections at the width `D` have equal projections at a width `I ≤ D`. -/
theorem width_of_full (p D I X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hID : Γ ⊢[PRAAx] le I D)
    (h : Γ ⊢[PRAAx] inst2 projectBody X (pairT p D) ≐ inst2 projectBody Y (pairT p D)) :
    Γ ⊢[PRAAx] inst2 projectBody X (pairT p I) ≐ inst2 projectBody Y (pairT p I) :=
  (shrink_projection p D I X hp hID).eqTrans
    ((scalar_vector_one_congr p I h).eqTrans (shrink_projection p D I Y hp hID).eqSymm)

omit [ModularCoefficients] [PackedMonicCoefficients] in
/-- A projected element is fixed by the unit of the target packet. -/
theorem project_width_fixed (p I U T A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hI : Γ ⊢[PRAAx] le one I) (hU : Γ ⊢[PRAAx] lt U (pw p I)) :
    Γ ⊢[PRAAx] coeffMul p I U T (coeffUnit p I U T) (inst2 projectBody A (pairT p I)) ≐
      inst2 projectBody A (pairT p I) := by
  have pos := le_trans Common.one_le_two hp
  refine (monic_unit_action _ _ _ _ _ hp hI hU).eqTrans ?_
  refine (scalar_right_congr _ _ _ (project_body p I A)).eqTrans ?_
  rw [coordinate_scale]
  exact (shrink_scalar _ _ _ _ pos (le_refl _)).eqTrans (project_body _ _ _).eqSymm

omit [ModularCoefficients] [PackedMonicCoefficients] in
/-- A projected series is fixed by the unit of the target packet. -/
theorem projected_width_series_fixed (p I U T N g : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hI : Γ ⊢[PRAAx] le one I) (hU : Γ ⊢[PRAAx] lt U (pw p I)) :
    Γ ⊢[PRAAx] jetAct p I U T N (coeffUnit p I U T) (jetMap projectBody N (pairT p I) g) ≐
      jetMap projectBody N (pairT p I) g := by
  refine sequence_congr_bounded jetActBody (jetMapBody projectBody) _ _ _ ?_
  ipra_enter [hi] with [hp,hI,hU] using [subst_jetActData,subst_jetMap,subst_inst2,subst_coeffMul,
    subst_coeffUnit,subst_pairT,pw]
  ipra_scope i sh Δ shifting [p,I,U,T,N,g]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_map_body projectBody _ _ _).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_map_at projectBody _ _ _ _ hi)).eqTrans ?_
  exact project_width_fixed p' I' U' T' (entry g' i) hp hI hU

omit [PackedMonicCoefficients] in
/-- The projections of two actions realized on the translated coordinate commute after
multiplication by the unit, in every row `m ≤ d < k`, at any width `I ≤ D`. -/
theorem projected_width_commute (p k D I R S U T d a r s f g m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hID : Γ ⊢[PRAAx] le I D)
    (homI : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p I U T (pairT p I))
    (hf : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) r (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) f)
    (hg : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g)
    (hm : Γ ⊢[PRAAx] le m d) :
    let x := pairT p I
    let red := jetMap projectBody (succ d) x
    let ev := evalJet p I U T d (succ d)
    let ū := coeffUnit p I U T
    Γ ⊢[PRAAx] coeffMul p I U T ū (entry (ev (red f) (red g)) m) ≐
      coeffMul p I U T ū (entry (ev (red g) (red f)) m) := by
  intro x red ev ū
  let q := pw p k
  have pos := le_trans Common.one_le_two hp.andE₁
  have hmN : Γ ⊢[PRAAx] lt m (succ d) := Common.lt_succ_of_le hm
  have tc := translated_commute p k D R S d a r s f g m hp hd hdk hD hR hf hg hm
  have tcI : Γ ⊢[PRAAx]
      scalarVector p I one (coeffMul q D R S (coeffUnit q D R S)
        (entry (evalJet q D R S d (succ d) f g) m)) ≐
      scalarVector p I one (coeffMul q D R S (coeffUnit q D R S)
        (entry (evalJet q D R S d (succ d) g f) m)) :=
    (shrink_scalar p D I _ pos hID).eqSymm.eqTrans
      ((scalar_vector_one_congr p I tc).eqTrans (shrink_scalar p D I _ pos hID))
  have side : ∀ A B : PTm n, Γ ⊢[PRAAx] coeffMul p I U T ū (entry (ev (red A) (red B)) m) ≐
      scalarVector p I one (coeffMul q D R S (coeffUnit q D R S) (entry (evalJet q D R S d (succ d) A B) m)) :=
    fun A B =>
      (mul_pair_congr _ _ _ _ (.eqRefl _) ((entry_congr
        (jet_map_eval projectBody q D R S p I U T x d (succ d) A B homI).eqSymm (.eqRefl m)).eqTrans
        (jet_map_at projectBody _ _ _ _ hmN))).eqTrans
      ((mul_pair_congr _ _ _ _ homI.andE₂.andE₁.eqSymm (.eqRefl _)).eqTrans
        ((coeff_map_mul projectBody _ _ _ _ _ _ _ _ x _ _ homI).eqSymm.eqTrans (project_body _ _ _)))
  exact (side f g).eqTrans (tcI.eqTrans (side g f).eqSymm)

/-- The projection at a width `I ≤ D` of an action realized by a unit-fixed multiplier `s`: no
constant term, and linear row the projection of `s`. -/
theorem projected_width_realization (p k D I R S U T d a s g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hID : Γ ⊢[PRAAx] le I D)
    (homI : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p I U T (pairT p I))
    (fixed : Γ ⊢[PRAAx] coeffMul (pw p k) D R S (coeffUnit (pw p k) D R S) s ≐ s)
    (real : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g) :
    let H := jetMap projectBody (succ d) (pairT p I) g
    Γ ⊢[PRAAx] jetVanish p I (succ d) H one ⋏ entry H one ≐ inst2 projectBody s (pairT p I) := by
  intro H
  let q := pw p k
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le d) hdk
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have full := projected_realization p k D R S d a s g hp hd hdk hD hR fixed real
  have homD := full_hom q p D R S zero hq h2 (base_divides_power p k h2 hk) hD hR
  have h0 : Γ ⊢[PRAAx] lt zero (succ d) := Common.lt_succ_of_le (zero_le d)
  have h1 : Γ ⊢[PRAAx] lt one (succ d) := Common.succ_le_succ hd
  have z0 : Γ ⊢[PRAAx] inst2 projectBody (entry g zero) (pairT p D) ≐
      inst2 projectBody (coeffZero q D) (pairT p D) :=
    (jet_map_at projectBody _ _ _ _ h0).eqSymm.eqTrans
      ((jet_vanish_at _ _ _ _ _ _ full.1 h0 (le_refl _)).eqTrans homD.andE₁.eqSymm)
  have z1 : Γ ⊢[PRAAx] inst2 projectBody (entry g one) (pairT p D) ≐ inst2 projectBody s (pairT p D) :=
    (jet_map_at projectBody _ _ _ _ h1).eqSymm.eqTrans full.2.1
  refine .andI (jet_vanish_of_constant _ _ _ _ ?_) ?_
  · exact (jet_map_at projectBody _ _ _ _ h0).eqTrans
      ((width_of_full p D I _ _ pos hID z0).eqTrans homI.andE₁)
  · exact (jet_map_at projectBody _ _ _ _ h1).eqTrans (width_of_full p D I _ _ pos hID z1)

omit [PackedMonicCoefficients] in
/-- The projected series of an action and of the multiplication by the primitive residue commute
in every row `m ≤ d < k`. -/
theorem null_speed_rows (p k D I R S U T d a s g m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D) (hU : Γ ⊢[PRAAx] lt U (pw p I))
    (homI : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p I U T (pairT p I))
    (real : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g)
    (hm : Γ ⊢[PRAAx] le m d) :
    let F := jetMap projectBody (succ d) (pairT p I) g
    let G := jetMap projectBody (succ d) (pairT p I)
      (scalarAction (pw p k) D R S d a (primitiveSeed p))
    Γ ⊢[PRAAx] entry (evalJet p I U T d (succ d) G F) m ≐ entry (evalJet p I U T d (succ d) F G) m := by
  intro F G
  let q := pw p k
  have h2 := hp.andE₁
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le d) hdk
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have hmN : Γ ⊢[PRAAx] lt m (succ d) := Common.lt_succ_of_le hm
  have unit := primitive_seed_unit p hp
  have hl : Γ ⊢[PRAAx] le one (primitiveSeed p) := by
    refine .orE (zero_or_succ (primitiveSeed p)) ?_ (Common.one_le_of_pos Prf.hyp0)
    exact .botE _ (unit.andE₂.wk.impE ((congrAp2 remF (.eqRefl _) (.eqRefl _)).eqTrans
      ((congrAp2 remF Prf.hyp0 (.eqRefl _)).eqTrans (rem_zero _))))
  have realg := translated_scalar_action p k D R S d a (primitiveSeed p) hp hq hD hR hd hl
  have pc := projected_width_commute p k D I R S U T d a _ _ _ _ m hp hd hdk hD hR hID homI real realg hm
  have fixedRow : ∀ X Z : PTm n,
      (Γ ⊢[PRAAx] jetAct p I U T (succ d) (coeffUnit p I U T) Z ≐ Z) →
      (Γ ⊢[PRAAx] coeffMul p I U T (coeffUnit p I U T)
        (entry (evalJet p I U T d (succ d) X Z) m) ≐ entry (evalJet p I U T d (succ d) X Z) m) :=
    fun X Z hZ =>
      (jet_act_at _ _ _ _ _ _ _ _ hmN).eqSymm.eqTrans (entry_congr
        ((eval_jet_act _ _ _ _ _ _ _ _ _ h2 hI hU).eqSymm.eqTrans
          (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) hZ)) (.eqRefl m))
  have fF := projected_width_series_fixed p I U T (succ d) g h2 hI hU
  have fG := projected_width_series_fixed p I U T (succ d)
    (scalarAction q D R S d a (primitiveSeed p)) h2 hI hU
  exact (fixedRow G F fF).eqSymm.eqTrans (pc.eqSymm.eqTrans (fixedRow F G fG))

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- A series with vanishing constant and linear rows vanishes below two. -/
theorem jet_vanish_two [Coefficients] (q F N A : PTm n)
    (h0 : Γ ⊢[PRAAx] jetVanish q F N A one) (h1 : Γ ⊢[PRAAx] entry A one ≐ coeffZero q F) :
    Γ ⊢[PRAAx] jetVanish q F N A two := by
  unfold jetVanish
  ipra_enter [hi,early] with [h0,h1] using [subst_jetVanish,subst_entry,subst_coeffZero]
  ipra_scope i sh Δ shifting [q,F,N,A]
  refine .orE (lt_or_eq_of_le (Common.le_of_lt_succ early)) ?_ ?_
  · exact jet_vanish_at _ _ _ _ _ _ h0.wk hi.wk Prf.hyp0
  · exact (entry_congr (.eqRefl _) Prf.hyp0).eqTrans h1.wk

/-- If the multiplier of an action projects to zero at the width `I`, the projected series of the
action vanishes below `p`. -/
theorem projected_null_speed_vanish (p k D I R S U T d a s g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D) (hU : Γ ⊢[PRAAx] lt U (pw p I))
    (homI : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p I U T (pairT p I))
    (fixed : Γ ⊢[PRAAx] coeffMul (pw p k) D R S (coeffUnit (pw p k) D R S) s ≐ s)
    (real : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g)
    (null : Γ ⊢[PRAAx] inst2 projectBody s (pairT p I) ≐ coeffZero p I)
    (size : Γ ⊢[PRAAx] le p (succ d)) :
    Γ ⊢[PRAAx] jetVanish p I (succ d) (jetMap projectBody (succ d) (pairT p I) g) p := by
  let q := pw p k
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le d) hdk
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have qpos := le_trans Common.one_le_two hq
  have unit := primitive_seed_unit p hp
  have hl : Γ ⊢[PRAAx] le one (primitiveSeed p) := by
    refine .orE (zero_or_succ (primitiveSeed p)) ?_ (Common.one_le_of_pos Prf.hyp0)
    exact .botE _ (unit.andE₂.wk.impE ((congrAp2 remF (.eqRefl _) (.eqRefl _)).eqTrans
      ((congrAp2 remF Prf.hyp0 (.eqRefl _)).eqTrans (rem_zero _))))
  have realg := translated_scalar_action p k D R S d a (primitiveSeed p) hp hq hD hR hd hl
  have rF := projected_width_realization p k D I R S U T d a s g hp hd hdk hD hR hID homI fixed real
  have rG := projected_width_realization p k D I R S U T d a _ _ hp hd hdk hD hR hID homI
    (scalar_unit_fixed q D R S (primitiveSeed p) hq hD hR) realg
  have f1 := jet_vanish_two p I (succ d) _ rF.andE₁ (rF.andE₂.eqTrans null)
  have G1 := rG.andE₂.eqTrans (map_scalar_value projectBody q D R S p I U T (pairT p I)
    (primitiveSeed p) qpos pos homI)
  have fix := projected_width_series_fixed p I U T (succ d) g h2 hI hU
  have comm : Γ ⊢[PRAAx] commuteRows p I U T d (jetMap projectBody (succ d) (pairT p I) g)
      (jetMap projectBody (succ d) (pairT p I)
        (scalarAction (pw p k) D R S d a (primitiveSeed p))) := by
    unfold commuteRows
    ipra_enter [hm] with [hp,hd,hdk,hD,hR,hI,hID,hU,homI,real] using [subst_jetRescale,subst_evalJet,
      subst_translatedCoordinate,subst_scalarAction,subst_jetMap,subst_inst2,subst_coeffHom,
      subst_primitiveSeed,subst_pairT,subst_entry,pw,Fermat.subst_prime]
    ipra_scope m sh Δ shifting [p,k,D,I,R,S,U,T,d,a,s,g]
    exact null_speed_rows p' k' D' I' R' S' U' T' d' a' s' g' m hp hd hdk hD hR hI hID hU homI real hm
  exact seed_vanish_below_prime p I U T d _ _ hp hI hU hd fix f1 rG.andE₁ G1 comm size

#print axioms scalar_vector_one_congr
#print axioms shrink_projection
#print axioms width_of_full
#print axioms project_width_fixed
#print axioms projected_width_series_fixed
#print axioms projected_width_commute
#print axioms projected_width_realization
#print axioms null_speed_rows
#print axioms jet_vanish_two
#print axioms projected_null_speed_vanish

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
