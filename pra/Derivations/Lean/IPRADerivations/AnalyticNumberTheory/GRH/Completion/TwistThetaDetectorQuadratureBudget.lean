import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaQuadratureSum
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexClockRescale
import IPRADerivations.Core.RewriteTactics

/-! The geometric first-moment budget and its uniform observation
allowance, with a common denominator across adjacent shells. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorQuadratureBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalNonnegativePowers (fraction_congr)
open RationalConvexClockRescale (fraction_rescale)
open RationalArithmetic (add)
open RationalArgmin (rationalLE rationalLE_congr)
open TwistThetaDetectorPanelMass (fraction_zero add_fraction_same)
open TwistThetaDyadicQuadrature (shellMass shell_mass_bound)
open TwistThetaQuadratureSum (weighted weighted_zero weighted_succ weighted_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def denominator (F P g : PTm n) : PTm n := pw two g*P*F
def localCoefficient (C W P g : PTm n) : PTm n := C*(W*P+num 3*pw two g)
def localBudget (K k F W P C g : PTm n) : PTm n :=
  fraction (localCoefficient C W P g*shellMass K k F g) (denominator F P g)

def accumulatedNumerator (K k F W P C g : PTm n) : PTm n :=
  C*(two*W*weighted K k F g*P+num 3*g*k*F*pw two g)

def accumulatedBudget (K k F W P C g : PTm n) : PTm n :=
  fraction (accumulatedNumerator K k F W P C g) (denominator F P g)

ipra_subst denominator
ipra_subst localCoefficient
ipra_subst localBudget
ipra_subst accumulatedNumerator
ipra_subst accumulatedBudget

private theorem denominator_positive (F P g : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hP : Γ ⊢[PRAAx] le one P) : Γ ⊢[PRAAx] le one (denominator F P g) := by
  ipra_pos with [hF,hP] using [denominator]

theorem zero_budget (K k F W P C : PTm n) (hF : Γ ⊢[PRAAx] le one F) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] accumulatedBudget K k F W P C zero ≐ RationalIntegerNormalization.integerCode (ZT.natLit 0) := by
  have read : Γ ⊢[PRAAx] accumulatedNumerator K k F W P C zero ≐ zero := by
    unfold accumulatedNumerator
    ipra_rw [weighted_zero K k F]
    ipra_ring
  exact (fraction_congr read (.eqRefl _)).eqTrans (fraction_zero _ (denominator_positive F P zero hF hP))

theorem add_shell_budget (K k F W P C g : PTm n) (hK : Γ ⊢[PRAAx] le one K)
    (hF : Γ ⊢[PRAAx] le one F) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rationalLE (add (accumulatedBudget K k F W P C g) (localBudget K k F W P C g))
      (accumulatedBudget K k F W P C (succ g)) := by
  let E := pw two g
  let M := shellMass K k F g
  let A := accumulatedNumerator K k F W P C g
  let B := localCoefficient C W P g*M
  let D := denominator F P g
  let D' := denominator F P (succ g)
  have hD := denominator_positive F P g hF hP
  have hD' := denominator_positive F P (succ g) hF hP
  have grow : Γ ⊢[PRAAx] D*two ≐ D' := by
    unfold D D' denominator
    ipra_rw [pw_succ two g]
    ipra_ring
  have total := (add_fraction_same A B D hD).eqTrans
    ((fraction_rescale (A+B) D two hD Common.one_le_two).eqSymm.eqTrans
      (fraction_congr (.eqRefl _) grow))
  have bound : Γ ⊢[PRAAx] le ((A+B)*two) (accumulatedNumerator K k F W P C (succ g)) := by
    have room := eq_add_of_le (shell_mass_bound (Γ := Γ) K k F g hK)
    apply le_of_eq_add (d := num 6*C*E*monus (k*F) M)
    unfold A B accumulatedNumerator localCoefficient
    ipra_rw [weighted_succ K k F g, pw_succ two g]
    ipra_lc 6*𝔞 C*𝔞 E*natEq room
  have scaled : Γ ⊢[PRAAx] rationalLE (fraction ((A+B)*two) D')
      (accumulatedBudget K k F W P C (succ g)) :=
    fraction_order _ _ _ _ hD' hD' (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left D' bound))
  exact rationalLE_congr total.eqSymm (.eqRefl _) scaled

theorem accumulated_bound (K k F W P C g : PTm n) (hK : Γ ⊢[PRAAx] le one K)
    (hF : Γ ⊢[PRAAx] le one F) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rationalLE (accumulatedBudget K k F W P C g)
      (fraction (C*(two*k*W*P+num 3*g*k)) P) := by
  let E := pw two g
  let A := accumulatedNumerator K k F W P C g
  let B := C*(two*k*W*P+num 3*g*k)
  let D := denominator F P g
  let L := E*F
  have hD := denominator_positive F P g hF hP
  have hL : Γ ⊢[PRAAx] le one L := by ipra_pos with [hF] using [L, E]
  have scale : Γ ⊢[PRAAx] fraction (B*L) D ≐ fraction B P :=
    (fraction_congr (.eqRefl _) (by unfold D L E denominator; ipra_ring)).eqTrans
      (fraction_rescale B P L hP hL)
  have geometric := le_trans (le_add_right (weighted K k F g) (k*F)) (weighted_bound K k F g hK)
  have bound : Γ ⊢[PRAAx] le A (B*L) := by
    unfold A B L E accumulatedNumerator
    ipra_le 2*𝔞 C*𝔞 W*𝔞 P*sl geometric
  have core : Γ ⊢[PRAAx] rationalLE (fraction A D) (fraction (B*L) D) :=
    fraction_order _ _ _ _ hD hD (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left D bound))
  exact rationalLE_congr (.eqRefl _) scale core

#print axioms add_shell_budget
#print axioms accumulated_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorQuadratureBudget
