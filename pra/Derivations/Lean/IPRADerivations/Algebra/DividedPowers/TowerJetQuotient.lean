import IPRADerivations.Algebra.DividedPowers.TowerTableQuotient
import IPRADerivations.Algebra.DividedPowers.TowerJetKernel
import IPRADerivations.Algebra.DividedPowers.OrdinaryConstants

/-! # The series ring of a tower's residue packet is a quotient by `X^I`

The counterpart of `TowerTableQuotient` for ordinary truncated series over the
tower packet `𝒜' = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)` and its residue packet
`𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)`:

* `towerJetResidue`: the residue map `Jet 𝒜' →+* Jet 𝒜̄`;
* `towerJetResidue_section`, `towerJetResidue_surjective`: evaluation at the
  generator, entry by entry, is a section, so the map is onto;
* `tower_jet_residue_power`: the constant series `X^I` has zero residue;
* `tower_jet_residue_ker`: the kernel is the principal ideal of the constant `X^I`;
* `towerJetQuotientEquiv`: `Jet 𝒜' ⧸ (X^I) ≃+* Jet 𝒜̄`, with the computation
  rule `towerJetQuotientEquiv_mk`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing (towerTableContext towerResidueTableContext
  towerParameterPower)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The residue map of the series rings of a ramified tower. -/
abbrev towerJetResidue (p q F G N A D I E a S T U0 L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    Jet (towerTableContext p q F N A D S U0 L hq hF) →+* Jet (towerResidueTableContext p G N A I T L hp hG) :=
  jetMapHom (towerTableContext p q F N A D S U0 L hq hF) (towerResidueTableContext p G N A I T L hp hG)
    (composeBody projectBody packedEvalBody)
    (pairT (pairT p F) (packedEvalData p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T
      (basis p G one) F))
    (tower_residue_parameter p q F G N A D I E a S T U0 hp hq hd hF hFD size hG hGI hIE haN lead
      high).andE₁

/-- Evaluation at the generator, entry by entry, is a section of the residue map on series. -/
theorem towerJetResidue_section (p q F G N A D I E a S T U0 L Z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    towerJetResidue p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high
        (ofJet (towerTableContext p q F N A D S U0 L hq hF) (jetMap packedEvalBody L
          (packedEvalData q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S (basis q F one) G) Z)) =
      ofJet (towerResidueTableContext p G N A I T L hp hG) Z :=
  congrArg Jet.mk (TableRing.tower_table_section p q F G N A D I E a S T U0 L Z
    hp hq hd hF hFD size hG hGI hIE haN lead high)

/-- The residue map of the series rings is onto. -/
theorem towerJetResidue_surjective (p q F G N A D I E a S T U0 L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    Function.Surjective (towerJetResidue p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high) := fun e => by
  induction e using jet_ind (towerResidueTableContext p G N A I T L hp hG) with
  | _ Z => exact ⟨_, towerJetResidue_section p q F G N A D I E a S T U0 L Z
      hp hq hd hF hFD size hG hGI hIE haN lead high⟩

/-- The constant series `X^I` has zero residue. -/
theorem tower_jet_residue_power (p q F G N A D I E a S T U0 L : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    towerJetResidue p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high
      (constant (towerTableContext p q F N A D S U0 L hq hF) (towerParameterPower p q F N A D S U0 a I)) = 0 :=
  congrArg Jet.mk (TableRing.tower_table_residue_power p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high)

/-- The kernel of the residue map is the principal ideal of the constant series `X^I`. -/
theorem tower_jet_residue_ker (p q F G N A D I E a S T U0 V L : PTm n)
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
    RingHom.ker (towerJetResidue p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high) =
      Ideal.span {constant (towerTableContext p q F N A D S U0 L hq hF) (towerParameterPower p q F N A D S U0 a I)} := by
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
    induction e using jet_ind (towerTableContext p q F N A D S U0 L hq hF) with
    | _ Y =>
      exact ⟨_, (_root_.mul_comm _ _).trans
        (tower_jet_kernel p q F G N A D I E a S T U0 V zero L Y hp hq hd hpred hF hFD size hG hGI
          hIE haN
          (scalar_image_vanish q q F N A a posq posq self high)
          (scalar_image_top q q F _ S N A a hq posq self hF1 hR haN lead)
          (scalar_image_vanish p q G N A a posp posq hd high)
          (scalar_image_top p q G _ T N A a hp posq hd hG1 hr haN lead)
          (scalar_image_monic q q two (weightedRoot q zero zero) zero N A a hq posq self h12 hR₂
            haN lead high)
          inv h).symm⟩
  · rintro ⟨u, rfl⟩
    rw [map_mul, tower_jet_residue_power p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high]
    exact MulZeroClass.mul_zero _

/-- The series ring of the residue packet is the quotient of the tower's series ring by `X^I`. -/
noncomputable def towerJetQuotientEquiv (p q F G N A D I E a S T U0 V L : PTm n)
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
    (Jet (towerTableContext p q F N A D S U0 L hq hF) ⧸
      Ideal.span {constant (towerTableContext p q F N A D S U0 L hq hF) (towerParameterPower p q F N A D S U0 a I)}) ≃+*
      Jet (towerResidueTableContext p G N A I T L hp hG) :=
  (Ideal.quotEquivOfEq (tower_jet_residue_ker p q F G N A D I E a S T U0 V L
    hp hq hd hF hFD size hG hGI hIE haN lead high hpred inv).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (towerJetResidue_surjective p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high))

/-- The quotient isomorphism sends the class of a series to its residue. -/
theorem towerJetQuotientEquiv_mk (p q F G N A D I E a S T U0 V L : PTm n)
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
    (e : Jet (towerTableContext p q F N A D S U0 L hq hF)) :
    towerJetQuotientEquiv p q F G N A D I E a S T U0 V L
        hp hq hd hF hFD size hG hGI hIE haN lead high hpred inv (Ideal.Quotient.mk _ e) =
      towerJetResidue p q F G N A D I E a S T U0 L hp hq hd hF hFD size hG hGI hIE haN lead high e := rfl

#print axioms towerJetResidue_section
#print axioms towerJetResidue_surjective
#print axioms tower_jet_residue_power
#print axioms tower_jet_residue_ker
#print axioms towerJetQuotientEquiv
#print axioms towerJetQuotientEquiv_mk

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
