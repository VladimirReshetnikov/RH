import IPRADerivations.Algebra.FiniteSeries.ResidueKernel
import IPRADerivations.Algebra.FiniteSeries.TowerResidueHom
import IPRADerivations.Algebra.FiniteSeries.PolyQuotientRing
import IPRADerivations.Algebra.FiniteSeries.MonicSequence

/-! # The kernel lift of the tower packet

In the tower packet `𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)`, `p ∣ q`, with
`X = f₀(Y)` and `U₀V = 1`, the residue map of `tower_residue_hom` goes to
`(ℤ/p)[y]/(f₀(y)^I) = k[X]/(X^I)`, `k = 𝔽_p[w]/(f₀)`, for `I + E = D`.

`tower_kernel_lift`: every `c` with zero residue is

  `c = X^I · e`,   `e = t(Y) + X^E · V · h(Y)`  (`towerCofactor`),

with `t` and `h` the sequences of numbers of `residue_kernel` for the monic
scalar polynomial `g = f₀^I`. So the kernel of the residue map is the ideal
`(X^I)`, with a computed quotient.

The general theorem gives `c = t(Y)·g(Y) + p·h(Y)`. Here `g(Y) = X^I`
(`packed_eval_scalar_power`) and `p = X^D·V = X^I·X^E·V`, because
`X^D = pU₀`. The two hypotheses of the general theorem on the residue map,
`ρ(Y) = y` and `g(y) = 0`, are `tower_residue_generator` and
`tower_residue_nilpotent`.

`tower_kernel_lift_monic` is the same statement with the monicity of `f₀`
given once, as a fact about its coefficient sequence modulo `q`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open MonicCoefficients (monic_unit_action monic_eval_basis generator_power)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [CoordinateCoefficients] in
/-- A scalar polynomial of degree `a`, evaluated at `X` from its jet or from its
coefficients. -/
theorem tower_eval_scalar (q F R S X N A a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N A) a)
    (haN : Γ ⊢[PRAAx] le (succ a) N) :
    Γ ⊢[PRAAx] towerEval q F R S X N (scalarImage q F N A) ≐ packedEval q F R S X (succ a) A :=
  (tower_eval_bound q F R S X N (scalarImage q F N A) (succ a) hq hF hR
    (bound_of_vanish_above _ _ _ _ _ hA) haN).eqTrans
      (tower_eval_packed q F R S X (succ a) N A hq hF hR haN)

omit [CoordinateCoefficients] in
/-- The scalar power `A^I`, evaluated at `X`, is the `I`-th power of `A(X)`. -/
theorem packed_eval_scalar_power (q F R S X N A a I : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N A) a)
    (haN : Γ ⊢[PRAAx] le (succ a) N) (size : Γ ⊢[PRAAx] lt (succ (I * a)) N) :
    Γ ⊢[PRAAx] packedEval q F R S X (succ (I * a)) (scalarPow N A I) ≐
      coeffPower q F R S (packedEval q F R S X (succ a) A) I := by
  have T := tower_eval_power q F R S X N (scalarImage q F N A) a I hq hF hR hA size
  unfold powerEvalFm at T
  have img := jet_power_image q F R S N A I hq hF hR
  have vJ : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N (scalarPow N A I)) (I * a) := by
    have v2 := vanish_of_cut q F N (I * a) T.andE₁
    ipra_rw [img] at v2 using [subst_jetVanishAbove]
    exact v2
  have ev := tower_eval_scalar q F R S X N (scalarPow N A I) (I * a) hq hF hR vJ (le_of_lt size)
  refine ev.eqSymm.eqTrans ?_
  refine (tower_eval_congr q F R S (.eqRefl X) (.eqRefl N) img).eqSymm.eqTrans ?_
  exact T.andE₂.eqTrans
    (coeff_power_congr q F R S (tower_eval_scalar q F R S X N A a hq hF hR hA haN) (.eqRefl I))

omit [CoordinateCoefficients] in
/-- The residue map of the tower packet sends the generator to the generator. -/
theorem tower_residue_generator (p q F G r T : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le two F) (hG : Γ ⊢[PRAAx] le two G) (hr : Γ ⊢[PRAAx] lt r (pw p G)) :
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (basis q F one)
        (pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)) ≐ basis p G one := by
  have hG1 := le_trans Common.one_le_two hG
  refine (compose_body projectBody packedEvalBody (basis q F one) (pairT p F) _).eqTrans ?_
  refine (congrInst2 packedEvalBody (project_body p F (basis q F one)) (.eqRefl _)).eqTrans ?_
  refine (monic_eval_at p G r T (basis p G one) F _).eqTrans ?_
  refine (monic_eval_congr p G r T (basis p G one) F (project_basis p q F F one hp hq (le_refl F))).eqTrans ?_
  exact (monic_eval_basis p G r T (basis p G one) F one hp hG1 hr hF).eqTrans
    (generator_power p G r T one hp hG hr hG)

/-- In the residue packet `(ℤ/p)[y]/(f₀(y)^I)` the scalar polynomial `f₀^I` vanishes
at the generator. -/
theorem tower_residue_nilpotent (p G N A I a T : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (size : Γ ⊢[PRAAx] lt (succ G) N) (haN : Γ ⊢[PRAAx] le (succ a) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove p G N (scalarImage p G N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage p G N A) a ≐ basis p G zero) :
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    Γ ⊢[PRAAx] packedEval p G r T (basis p G one) (succ G) (scalarPow N A I) ≐ coeffZero p G := by
  intro r
  have pos := le_trans Common.one_le_two hp
  have hG1 := le_trans Common.one_le_two hG
  have hr : Γ ⊢[PRAAx] lt r (pw p G) := generator_relation_lt p G _ pos
  have sub := monic_substitution p G N A I a T (coeffZero p G) hp hG hGI size hA top
    (Coefficients.scalar_zero_vec p G one)
  have sizeI : Γ ⊢[PRAAx] lt (succ (I * a)) N := lt_congr (congrSucc hGI.eqSymm) (.eqRefl N) size
  have pw := packed_eval_scalar_power p G r T (basis p G one) N A a I hp hG1 hr hA haN sizeI
  refine (packed_eval_length_congr p G r T (basis p G one) _ (congrSucc hGI.eqSymm)).eqTrans ?_
  refine pw.eqTrans ?_
  exact (coeff_power_congr p G r T
    (tower_eval_scalar p G r T (basis p G one) N A a hp hG1 hr hA haN).eqSymm (.eqRefl I)).eqTrans sub

/-- The explicit quotient by `X^I` of an element of the tower packet with zero residue. -/
def towerCofactor (p q F R S S₂ N A a I E G V c : PTm n) :=
  coeffAdd q F
    (packedEval q F R S (basis q F one) (E * a)
      (scalarQuotient q S₂ N (scalarPow N A I) G c (E * a)))
    (coeffMul q F R S (coeffPower q F R S (packedEval q F R S (basis q F one) (succ a) A) E)
      (coeffMul q F R S V (packedEval q F R S (basis q F one) G
        (residueCofactor p q S₂ N (scalarPow N A I) G c (E * a)))))

variable [PackedMonicCoefficients]

/-- The kernel of the residue map of the tower packet is the ideal `(X^I)`. -/
theorem tower_kernel_lift (p q F G N A D I E a S T U0 V S₂ c : PTm n)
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
    (hz : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) c
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) ≐
          coeffZero p G) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    Γ ⊢[PRAAx] coeffScale q F one c ≐
      coeffMul q F R S (coeffPower q F R S X I) (towerCofactor p q F R S S₂ N A a I E G V c) := by
  intro R X
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
  let Y := basis q F one
  let y := basis p G one
  let g := scalarPow N A I
  let m := E * a
  let x := pairT (pairT p F) (packedEvalData p G r T y F)
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hr : Γ ⊢[PRAAx] lt r (pw p G) := generator_relation_lt p G _ posp
  have hR₂ : Γ ⊢[PRAAx] lt (weightedRoot q zero zero) (pw q two) := weighted_root_lt q zero two zero posq h12
  -- sizes
  have hFG : Γ ⊢[PRAAx] G + m ≐ F :=
    (congrAdd hGI.eqSymm (.eqRefl m)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] I * a + E * a ≐ (I + E) * a).eqTrans
        ((congrMul hIE (.eqRefl a)).eqTrans hFD))
  have sizeG : Γ ⊢[PRAAx] lt (succ G) N :=
    lt_of_le_of_lt (le_congr (.eqRefl _)
      ((by ipra_ring : Γ ⊢[PRAAx] succ G + m ≐ succ (G + m)).eqTrans (congrSucc hFG))
      (le_add_right (succ G) m)) size
  have sizeI : Γ ⊢[PRAAx] lt (succ (I * a)) N := lt_congr (congrSucc hGI.eqSymm) (.eqRefl N) sizeG
  have hN0 : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le _) size
  have hGN : Γ ⊢[PRAAx] lt G N := lt_of_le_of_lt (le_succ_self G) sizeG
  -- the residue map and its two properties
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T x :=
    tower_residue_hom p q F G N A D I E a S zero T U0 hp hq hd hpred hF hFD size hG hGI hIE hAp topp
  have gen : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) Y x ≐ y :=
    tower_residue_generator p q F G r T hp hq hF hG hr
  have nil : Γ ⊢[PRAAx] packedEval p G r T y (succ G) g ≐ coeffZero p G :=
    tower_residue_nilpotent p G N A I a T hp hG hGI sizeG haN hAp topp
  -- `f₀^I` is monic of degree `G` over the dual numbers
  have hg : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) G :=
    poly_monic_congr_both q two (weightedRoot q zero zero) S₂ N
      (jet_power_image q two (weightedRoot q zero zero) S₂ N A I hq h12 hR₂)
      ((by ipra_ring : Γ ⊢[PRAAx] a * I ≐ I * a).eqTrans hGI)
      (poly_monic_power q two (weightedRoot q zero zero) S₂ N (scalarImage q two N A) a I hq h12 hR₂ hN0 hA₂
        (lt_congr ((by ipra_ring : Γ ⊢[PRAAx] a * I ≐ I * a).eqTrans hGI).eqSymm (.eqRefl N) hGN))
  have kern := residue_kernel (composeBody projectBody packedEvalBody) p q F R S G r T x S₂ N g m c
    hp hq hd hF hR hG hr hFG (le_of_lt size) hg hom gen nil hz
  -- `g(Y) = X^I` and `X^D = pU₀`
  have gY : Γ ⊢[PRAAx] packedEval q F R S Y (succ G) g ≐ coeffPower q F R S X I :=
    (packed_eval_length_congr q F R S Y g (congrSucc hGI.eqSymm)).eqTrans
      (packed_eval_scalar_power q F R S Y N A a I hq hF1 hR hAq haN sizeI)
  have root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 :=
    (coeff_power_congr q F R S
      (tower_eval_scalar q F R S Y N A a hq hF1 hR hAq haN).eqSymm (.eqRefl D)).eqTrans
      (monic_substitution q F N A D a S (coeffScale q F p U0) hq hF hFD size hAq topq
        (coeff_scale_one_scale q F p U0 posq))
  let tY := packedEval q F R S Y m (scalarQuotient q S₂ N g G c m)
  let H := packedEval q F R S Y G (residueCofactor p q S₂ N g G c m)
  let XI := coeffPower q F R S X I
  let XE := coeffPower q F R S X E
  -- `X^I · (X^E · (V · H)) = p · H`
  have low : Γ ⊢[PRAAx] coeffMul q F R S XI (coeffMul q F R S XE (coeffMul q F R S V H)) ≐
      coeffScale q F p H := by
    have prod : Γ ⊢[PRAAx] coeffMul q F R S XI XE ≐ coeffScale q F p U0 :=
      (coeff_power_add q F R S X I E hq hF1 hR).eqSymm.eqTrans
        ((coeff_power_congr q F R S (.eqRefl X) hIE).eqTrans root)
    refine (coeff_mul_assoc q F R S XI XE _ hq hF1 hR).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S prod (.eqRefl _)).eqTrans ?_
    refine (coeff_scalar_left q F R S p U0 _ posq).eqTrans ?_
    refine scalar_right_congr q F p ((coeff_mul_assoc q F R S U0 V H hq hF1 hR).eqSymm.eqTrans ?_)
    exact (mul_pair_congr q F R S inv (.eqRefl H)).eqTrans
      ((monic_unit_action q F R S H hq hF1 hR).eqTrans (monic_eval_reduced q F R S Y G _ posq))
  refine kern.eqTrans ?_
  refine Prf.eqTrans (sum_congr q F ?_ low.eqSymm) (mul_add_vec q F R S XI tY _ posq).eqSymm
  exact (mul_pair_congr q F R S (.eqRefl tY) gY).eqTrans (coeff_mul_comm q F R S tY XI posq hF1)

/-- The kernel lift, with `f₀` monic of degree `a` as a sequence of numbers modulo `q`. -/
theorem tower_kernel_lift_monic (p q F G N A D I E a S T U0 V S₂ c : PTm n)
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
    (hz : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) c
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) ≐
          coeffZero p G) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    Γ ⊢[PRAAx] coeffScale q F one c ≐
      coeffMul q F R S (coeffPower q F R S X I) (towerCofactor p q F R S S₂ N A a I E G V c) := by
  intro R X
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have self : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hr : Γ ⊢[PRAAx] lt (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) (pw p G) :=
    generator_relation_lt p G _ posp
  have hR₂ : Γ ⊢[PRAAx] lt (weightedRoot q zero zero) (pw q two) := weighted_root_lt q zero two zero posq h12
  exact tower_kernel_lift p q F G N A D I E a S T U0 V S₂ c hp hq hd hpred hF hFD size hG hGI hIE haN
    (scalar_image_vanish q q F N A a posq posq self high)
    (scalar_image_top q q F R S N A a hq posq self hF1 hR haN lead)
    (scalar_image_vanish p q G N A a posp posq hd high)
    (scalar_image_top p q G _ T N A a hp posq hd hG1 hr haN lead)
    (scalar_image_monic q q two (weightedRoot q zero zero) S₂ N A a hq posq self h12 hR₂ haN lead high)
    inv hz

#print axioms packed_eval_scalar_power
#print axioms tower_residue_generator
#print axioms tower_residue_nilpotent
#print axioms tower_kernel_lift
#print axioms tower_kernel_lift_monic

end LeanProofs.IPRA.Algebra.FiniteSeries
