import IPRADerivations.Algebra.FiniteSeries.TowerSourceLift
import IPRADerivations.Algebra.FiniteSeries.TowerRoot
import IPRADerivations.Algebra.FiniteSeries.TowerParameterUnit

/-! # The tower packet at a prime power, with its source lift, in one statement

For `q = p^k` and a monic sequence `A` of degree `a` (a statement on numbers),
the packet `(ℤ/q)[Y]/(f₀(Y)^D − pU₀)` with `X = f₀(Y)` satisfies the conditions
that the completion reads from a parameter packet: the relation is below
`q^F`, `X^D = pU₀`, and `U₀V = 1` (`tower_parameter_power_monic` for the first
two). `tower_source_packet` joins them with the source lift
`W · exp(B + X^I · Ew) = W · exp(P)` and the lowness of the word residual `Ew`.
Its hypotheses on `p` and `k` are `2 ≤ p` and `1 ≤ k` only: divisibility of
`q` by `p` and the residue of `q − 1` are derived. This is the form that a
wrapper for a routed network applies with `k = 2d` and the coupling exponent
for `B`.

`tower_source_packet_residue` takes, in place of the inverse `V` of `U₀`, an
element `w₀` whose residue in the field `𝔽_p[y]/(f₀)` is inverse to that of
`U₀`; the inverse is then the term `towerParameterInverse`, by
`tower_parameter_unit`. It needs a residue field of degree at least two. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem tower_parameter_power_monic (p k F N A D a S U0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0)))) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    Γ ⊢[PRAAx] lt R (pw q F) ⋏
      coeffPower q F R S (packedEval q F R S (basis q F one) (succ a) A) D ≐ coeffScale q F p U0 := by
  intro q R
  have posq : Γ ⊢[PRAAx] le one q := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have self : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  exact .andI hR (tower_parameter_power p k F N A D a S U0 hq hF hFD size haN
    (scalar_image_vanish q q F N A a posq posq self high)
    (scalar_image_top q q F R S N A a hq posq self hF1 hR haN lead))

variable [PackedMonicCoefficients]

theorem tower_source_packet (p k F G N A D I E a S T U0 V S₂ d L P B W t m : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv : Γ ⊢[PRAAx] coeffMul (pw p k) F
      (generatorRelation (pw p k) F (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0))) S U0 V ≐
        coeffUnit (pw p k) F
          (generatorRelation (pw p k) F (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0))) S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) P)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) P (wordBlock d L * two))
    (norm : Γ ⊢[PRAAx] jetAdd (pw p k) F (wordLength d L) (jetZero (pw p k) F (wordLength d L)) P ≐ P)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p k) F B two)
    (same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) P ≐
        jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F))
        (wordTable d L (pw p k) F B)) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let M := wordLength d L
    let Ew := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    Γ ⊢[PRAAx] le one F ⋏ lt R (pw q F) ⋏
      (coeffPower q F R S X D ≐ coeffScale q F p U0) ⋏
      (coeffMul q F R S U0 V ≐ coeffUnit q F R S) ⋏
      wordLow d L q F Ew two ⋏
      (jetMul q F R S M (wordTable d L q F W)
          (jetExponential p t F R S X d M
            (jetAdd q F M (wordTable d L q F B)
              (jetAct q F R S M (coeffPower q F R S X I) (wordTable d L q F Ew))) m) ≐
        jetMul q F R S M (wordTable d L q F W) (jetExponential p t F R S X d M P m)) := by
  intro q R X M Ew
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q := dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hpred := pred_rem_of_dvd p q posp posq hd
  have par := tower_parameter_power_monic p k F N A D a S U0 hq hF hFD size haN lead high
  have lift := tower_source_lift p q F G N A D I E a S T U0 V S₂ d L P B W t m hp hq hd hpred hF hFD size
    hG hGI hIE haN lead high inv supp low norm other same
  exact .andI (le_trans Common.one_le_two hF) (.andI par.andE₁ (.andI par.andE₂ (.andI inv
    (.andI lift.andE₁ lift.andE₂))))

/-- The inverse of the unit `U₀` of the relation that `tower_parameter_unit` constructs from an
element `w₀` whose residue in the field is inverse to that of `U₀`; here `1 + E₁ = D`. -/
def towerParameterInverse (p k F N A D E₁ a S S₂ U0 w0 : PTm n) : PTm n :=
  let q := pw p k
  let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
  let Y := basis q F one
  let d := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S U0 w0)
  let tY := packedEval q F R S Y (E₁ * a) (scalarQuotient q S₂ N A a d (E₁ * a))
  let H := packedEval q F R S Y a (residueCofactor p q S₂ N A a d (E₁ * a))
  let m := coeffMul q F R S tY (packedEval q F R S Y (succ a) A)
  let G := geometric q F R S m D
  let h₂ := coeffAdd q F (coeffMul q F R S H G) (coeffMul q F R S (coeffPower q F R S tY D) U0)
  coeffMul q F R S (coeffMul q F R S w0 G) (geometric q F R S (coeffScale q F p h₂) k)

theorem tower_source_packet_residue (p k F G N A D I E E₁ a S T T₁ U0 w0 S₂ d L P B W t m : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hE₁ : Γ ⊢[PRAAx] one + E₁ ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T₁ (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T₁ (inst2 (composeBody projectBody packedEvalBody) U0 x)
          (inst2 (composeBody projectBody packedEvalBody) w0 x) ≐ coeffUnit p a r T₁)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) P)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) P (wordBlock d L * two))
    (norm : Γ ⊢[PRAAx] jetAdd (pw p k) F (wordLength d L) (jetZero (pw p k) F (wordLength d L)) P ≐ P)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p k) F B two)
    (same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) P ≐
        jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F))
        (wordTable d L (pw p k) F B)) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let M := wordLength d L
    let V := towerParameterInverse p k F N A D E₁ a S S₂ U0 w0
    let Ew := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    Γ ⊢[PRAAx] le one F ⋏ lt R (pw q F) ⋏
      (coeffPower q F R S X D ≐ coeffScale q F p U0) ⋏
      (coeffMul q F R S U0 V ≐ coeffUnit q F R S) ⋏
      wordLow d L q F Ew two ⋏
      (jetMul q F R S M (wordTable d L q F W)
          (jetExponential p t F R S X d M
            (jetAdd q F M (wordTable d L q F B)
              (jetAct q F R S M (coeffPower q F R S X I) (wordTable d L q F Ew))) m) ≐
        jetMul q F R S M (wordTable d L q F W) (jetExponential p t F R S X d M P m)) := by
  intro q R X M V Ew
  have inv := tower_parameter_unit p k F N A D E₁ a S T₁ U0 S₂ w0 hp hk hF hFD size ha hE₁ haN lead high resid
  exact tower_source_packet p k F G N A D I E a S T U0 V S₂ d L P B W t m hp hk hF hFD size hG hGI hIE haN
    lead high inv supp low norm other same

#print axioms tower_parameter_power_monic
#print axioms tower_source_packet
#print axioms tower_source_packet_residue

end LeanProofs.IPRA.Algebra.FiniteSeries
