import IPRADerivations.Algebra.DividedPowers.TowerTableKernel
import IPRADerivations.Algebra.DividedPowers.TowerTableSection
import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import IPRADerivations.Algebra.FiniteSeries.MonicSequence
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span

/-! # The table ring of a tower's residue packet is a quotient by `X^I`

For the tower packet `𝒜' = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)` with parameter
`X = f₀(Y)` and its residue packet `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)`, with `f₀` given
as a sequence of numbers that is monic of degree `a` modulo `q`:

* `towerTableContext`, `towerResidueTableContext`: the two table contexts at a length `L`;
* `towerTableResidue`: the residue map of the table rings;
* `tower_table_residue_power`: the constant `X^I` has zero residue;
* `tower_table_residue_ker`: the kernel is the principal ideal of the constant `X^I`;
* `towerTableQuotientEquiv`: `Carrier 𝒜' ⧸ (X^I) ≃+* Carrier 𝒜̄`, with the
  computation rule `towerTableQuotientEquiv_mk`.

The kernel uses an inverse `V` of `U₀` in `𝒜'` and `(q − 1) mod p = p − 1`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The table context of the tower packet `(ℤ/q)[Y]/(f₀(Y)^D − pU₀)` at the length `L`. -/
abbrev towerTableContext (p q F N A D S U0 L : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le two F) : TableContext Γ :=
  ⟨q, F, generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0)), S, L, hq,
    le_trans Common.one_le_two hF, generator_relation_lt q F _ (le_trans Common.one_le_two hq)⟩

/-- The table context of the residue packet `(ℤ/p)[y]/(f₀(y)^I)` at the length `L`. -/
abbrev towerResidueTableContext (p G N A I T L : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hG : Γ ⊢[PRAAx] le two G) : TableContext Γ :=
  ⟨p, G, generatorRelation p G (substitutionVector p G N A I (coeffZero p G)), T, L, hp,
    le_trans Common.one_le_two hG, generator_relation_lt p G _ (le_trans Common.one_le_two hp)⟩

/-- The power `X^I` of the tower parameter `X = f₀(Y)`. -/
abbrev towerParameterPower (p q F N A D S U0 a I : PTm n) : PTm n :=
  coeffPower q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
    (packedEval q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
      (basis q F one) (succ a) A) I

/-- The residue map of the table rings of a ramified tower. -/
abbrev towerTableResidue (p q F G N A D I E a S T U0 L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    Carrier (towerTableContext p q F N A D S U0 L hq hF) →+* Carrier (towerResidueTableContext p G N A I T L hp hG) :=
  coefficientMap (towerTableContext p q F N A D S U0 L hq hF) (towerResidueTableContext p G N A I T L hp hG)
    (composeBody projectBody packedEvalBody)
    (pairT (pairT p F) (packedEvalData p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T
      (basis p G one) F))
    (tower_residue_parameter p q F G N A D I E a S T U0 hp hq hd hF hFD size hG hGI hIE haN lead
      high).andE₁ (le_refl L)

/-- The residue map of the table rings is onto. -/
theorem towerTableResidue_surjective (p q F G N A D I E a S T U0 L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    Function.Surjective (towerTableResidue p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high) :=
  tower_table_surjective p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high

/-- The constant `X^I` has zero residue. -/
theorem tower_table_residue_power (p q F G N A D I E a S T U0 L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    towerTableResidue p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high
      (constantTable (towerTableContext p q F N A D S U0 L hq hF) (towerParameterPower p q F N A D S U0 a I)) = 0 := by
  have z := tower_residue_power_zero p q F G N A D I E a S T U0
    (coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    hp hq hd hF hFD size hG hGI hIE haN lead high
  have e1 : constantTable (towerTableContext p q F N A D S U0 L hq hF) (towerParameterPower p q F N A D S U0 a I) =
      constantTable (towerTableContext p q F N A D S U0 L hq hF)
        (coeffMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S
          (towerParameterPower p q F N A D S U0 a I)
          (coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)) :=
    ((constant_table_mul (towerTableContext p q F N A D S U0 L hq hF) _ _).trans
      ((congrArg (constantTable (towerTableContext p q F N A D S U0 L hq hF) (towerParameterPower p q F N A D S U0 a I) * ·)
        (constant_table_one (towerTableContext p q F N A D S U0 L hq hF))).trans (_root_.mul_one _))).symm
  exact (congrArg _ e1).trans ((coefficientMap_constant _ _ _ _ _ _ _).trans
    ((constant_table_congr (towerResidueTableContext p G N A I T L hp hG) z).trans (constant_table_zero _)))

/-- The kernel of the residue map is the principal ideal of the constant `X^I`. -/
theorem tower_table_residue_ker (p q F G N A D I E a S T U0 V L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (inv : Γ ⊢[PRAAx] coeffMul q F
      (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S) :
    RingHom.ker (towerTableResidue p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high) =
      Ideal.span {constantTable (towerTableContext p q F N A D S U0 L hq hF) (towerParameterPower p q F N A D S U0 a I)} := by
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have self : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have hR := generator_relation_lt (Γ := Γ) q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hr := generator_relation_lt (Γ := Γ) p G (substitutionVector p G N A I (coeffZero p G)) posp
  have hR₂ : Γ ⊢[PRAAx] lt (weightedRoot q zero zero) (pw q two) :=
    weighted_root_lt q zero two zero posq h12
  ext e
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  constructor
  · intro h
    induction e using table_ind (towerTableContext p q F N A D S U0 L hq hF) with
    | _ Y =>
      exact ⟨_, (_root_.mul_comm _ _).trans
        (tower_table_kernel p q F G N A D I E a S T U0 V zero L Y hp hq hd hpred hF hFD size hG hGI
          hIE haN
          (scalar_image_vanish q q F N A a posq posq self high)
          (scalar_image_top q q F _ S N A a hq posq self hF1 hR haN lead)
          (scalar_image_vanish p q G N A a posp posq hd high)
          (scalar_image_top p q G _ T N A a hp posq hd hG1 hr haN lead)
          (scalar_image_monic q q two (weightedRoot q zero zero) zero N A a hq posq self h12 hR₂
            haN lead high)
          inv h).symm⟩
  · rintro ⟨u, rfl⟩
    rw [map_mul, tower_table_residue_power p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high]
    exact MulZeroClass.mul_zero _

/-- The table ring of the residue packet is the quotient of the tower's table ring by `X^I`. -/
noncomputable def towerTableQuotientEquiv (p q F G N A D I E a S T U0 V L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (inv : Γ ⊢[PRAAx] coeffMul q F
      (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S) :
    (Carrier (towerTableContext p q F N A D S U0 L hq hF) ⧸
      Ideal.span {constantTable (towerTableContext p q F N A D S U0 L hq hF) (towerParameterPower p q F N A D S U0 a I)}) ≃+*
      Carrier (towerResidueTableContext p G N A I T L hp hG) :=
  (Ideal.quotEquivOfEq (tower_table_residue_ker p q F G N A D I E a S T U0 V L
    hp hq hd hF hFD size hG hGI hIE haN lead high hpred inv).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (towerTableResidue_surjective p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high))

/-- The quotient isomorphism sends the class of a table to its residue. -/
theorem towerTableQuotientEquiv_mk (p q F G N A D I E a S T U0 V L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (inv : Γ ⊢[PRAAx] coeffMul q F
      (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (e : Carrier (towerTableContext p q F N A D S U0 L hq hF)) :
    towerTableQuotientEquiv p q F G N A D I E a S T U0 V L
        hp hq hd hF hFD size hG hGI hIE haN lead high hpred inv (Ideal.Quotient.mk _ e) =
      towerTableResidue p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high e := rfl

#print axioms towerTableResidue_surjective
#print axioms tower_table_residue_power
#print axioms tower_table_residue_ker
#print axioms towerTableQuotientEquiv
#print axioms towerTableQuotientEquiv_mk

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
