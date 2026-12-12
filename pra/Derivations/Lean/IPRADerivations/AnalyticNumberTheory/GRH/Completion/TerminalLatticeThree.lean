import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeMonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCommuting

/-! Build one nonsingular p-local basis for three commuting actions
by successive extensions from the unit matrix. Each extension keeps
the previous maps. The relations are tested at the intermediate
bases, with no existential choices of matrices or minors. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (lift)
open TerminalLatticeMap (carries)
open TerminalLocalCoefficient (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def single (p X m : PTm n) := basis p X (unit m) m
def double (p X Y m : PTm n) := basis p Y (single p X m) m
def joint (p X Y Z m : PTm n) := basis p Z (double p X Y m) m

def firstMap (p X Y Z m C : PTm n) :=
  inherited p Z (double p X Y m) m
    (inherited p Y (single p X m) m (representation p X (unit m) m C))

def secondMap (p X Y Z m C : PTm n) :=
  inherited p Z (double p X Y m) m (representation p Y (single p X m) m C)

def thirdMap (p X Y Z m C : PTm n) := representation p Z (double p X Y m) m C

def monic (p X B m C : PTm n) := coefficients p C m ⋏ relation X B m C

def relations (p X Y Z m C D E : PTm n) :=
  monic p X (unit m) m C ⋏ monic p Y (single p X m) m D ⋏ monic p Z (double p X Y m) m E

def maps (p X Y Z m C D E : PTm n) :=
  let L := joint p X Y Z m
  nonzero (determinant L m) ⋏
    carries p (lift X m) L L (firstMap p X Y Z m C) m ⋏
    carries p (lift Y m) L L (secondMap p X Y Z m D) m ⋏
    carries p (lift Z m) L L (thirdMap p X Y Z m E) m

ipra_subst single
ipra_subst double
ipra_subst joint
ipra_subst firstMap
ipra_subst secondMap
ipra_subst thirdMap
ipra_subst monic [TerminalLocalCoefficient.subst_coefficients,subst_relation]
ipra_subst relations [subst_monic,subst_single,subst_double,TerminalIndexedCompanion.subst_unit]

theorem simultaneous (p X Y Z m C D E : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (xy : Γ ⊢[PRAAx] commutes Y (lift X m) m)
    (xz : Γ ⊢[PRAAx] commutes Z (lift X m) m)
    (yz : Γ ⊢[PRAAx] commutes Z (lift Y m) m)
    (h : Γ ⊢[PRAAx] relations p X Y Z m C D E) :
    Γ ⊢[PRAAx] maps p X Y Z m C D E := by
  have b := (TerminalStandardPower.basis p m hp).andE₁
  have l := nonsingular p X (unit m) m hp b
  have r := nonsingular p Y (single p X m) m hp l
  have t := nonsingular p Z (double p X Y m) m hp r
  have a := extend p X (unit m) m C hp b h.andE₁.andE₁ h.andE₁.andE₂
  have c := extend p Y (single p X m) m D hp l h.andE₂.andE₁.andE₁ h.andE₂.andE₁.andE₂
  have e := extend p Z (double p X Y m) m E hp r h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂
  have f := inherit_map p Y (single p X m) m (lift X m) (representation p X (unit m) m C) hp l xy a
  have u := inherit_map p Z (double p X Y m) m (lift X m)
    (inherited p Y (single p X m) m (representation p X (unit m) m C)) hp r xz f
  have v := inherit_map p Z (double p X Y m) m (lift Y m) (representation p Y (single p X m) m D) hp r yz c
  exact .andI t (.andI u (.andI v e))

#print axioms simultaneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
