import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDyadicQuadrature
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexClockRescale
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Foundations.DyadicNames
import IPRADerivations.DiophantineNumberTheory.FractionCount
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.RewriteTactics

/-!
# The finite left-endpoint grid for the theta detector

The mesh has denominator `T*K`. Its unscaled numerators begin at `K`
and end at `16*T*K`. The clipped dyadic boundaries partition precisely
those numerators, with empty shells after the endpoint.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalArithmetic (multiply)
open Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact fact_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul)
open LeanProofs.IPRA.Foundations.DyadicNames (monus_anti)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open TwistThetaDyadicQuadrature (shellStart shellMass)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def meshFactor (T N : PTm n) : PTm n := pw two (num 24)*T*T*pw (succ N) (num 4)
def gridEnd (K T : PTm n) : PTm n := num 16*T*K
def panelCount (K T : PTm n) : PTm n := monus (num 16*T) one*K
def harmonicScale (K T : PTm n) : PTm n := fact (gridEnd K T)
def shellCount (W : PTm n) : PTm n := num 4+binaryLength W
def clippedStart (K T k g : PTm n) : PTm n :=
  monus (gridEnd K T) (monus (gridEnd K T) (shellStart K k g))

def clippedMass (K T k F g : PTm n) : PTm n :=
  monus (S (monus (clippedStart K T k (succ g)) one) F)
    (S (monus (clippedStart K T k g) one) F)

ipra_subst meshFactor
ipra_subst gridEnd
ipra_subst panelCount
ipra_subst harmonicScale
ipra_subst shellCount
ipra_subst clippedStart
ipra_subst clippedMass [subst_ap2]

theorem endpoint (K T : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] K+panelCount K T ≐ gridEnd K T := by
  have h : Γ ⊢[PRAAx] le one (num 16*T) := by ipra_pos with [hT]
  have split := eq_add_of_le h
  unfold panelCount gridEnd
  ipra_lc -Groth.ι (IPRA.Q.mk Γ K)*natEq split

theorem mesh_factor_positive (T N : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le one (meshFactor T N) := by
  ipra_pos with [hT] using [meshFactor]

theorem panel_node_inside (K T i : PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (hi : Γ ⊢[PRAAx] lt i (panelCount K T)) : Γ ⊢[PRAAx] lt (K+i) (gridEnd K T) := by
  ipra_le! with [endpoint K T hT, hi]

/-- The harmonic factor (1/(K+i)) is exactly the step divided by the node. -/
theorem harmonic_factor (K T i : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] multiply (fraction one (K+i)) (fraction (K+i) (T*K)) ≐ fraction one (T*K) := by
  have hNode : Γ ⊢[PRAAx] le one (K+i) := by ipra_pos with [hK]
  have hMesh : Γ ⊢[PRAAx] le one (T*K) := by ipra_pos with [hK,hT]
  ipra_rw [RationalNonnegativePowers.fraction_multiply one (K+i) (K+i) (T*K) hNode hMesh,
    mul_comm (K+i) (T*K), RationalConvexClockRescale.fraction_rescale one (T*K) (K+i) hMesh hNode]

/-- Clearing by an endpoint factorial makes every harmonic weight exact on
the actual detector grid. -/
theorem harmonic_quotient_exact (K T i : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hi : Γ ⊢[PRAAx] lt i (panelCount K T)) :
    Γ ⊢[PRAAx] fraction (quo (harmonicScale K T) (K+i)) (harmonicScale K T) ≐ fraction one (K+i) := by
  let F := harmonicScale K T
  let j := K+i
  let q := quo F j
  have hj : Γ ⊢[PRAAx] le one j := by ipra_pos with [hK] using [j]
  have hF : Γ ⊢[PRAAx] F ≐ succ (pred F) := fact_pos (gridEnd K T)
  have e := Common.pos_of_one_le hj
  have divides := eq_of_dvd (dvd_fact (le_congr e (.eqRefl _) (le_of_lt (panel_node_inside K T i hT hi))))
  ipra_rw [← e] at divides
  have hq := Common.one_le_of_pos (pos_of_eq_mul hF divides)
  have rescale := RationalConvexClockRescale.fraction_rescale one j q hj hq
  change Γ ⊢[PRAAx] F ≐ j*q at divides
  ipra_rw [one_mul q, ← divides] at rescale
  exact rescale

theorem final_shell_covers (K k W : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (gridEnd K (pw W k)) (shellStart K k (shellCount W)) := by
  let b := binaryLength W
  have hb := (binary_length_correct (Γ := Γ) W).andE₁
  have e : Γ ⊢[PRAAx] pw two (num 4)*pw (pw two b) k ≐ pw two (num 4+k*b) := by ipra_pow_eq
  have exponents : Γ ⊢[PRAAx] le (num 4+k*b) (k*shellCount W) := by ipra_le! with [hk] using [shellCount, b]
  have cover := le_trans (mul_le_mul_left (pw two (num 4)) (pw_le_pw k hb))
    (le_congr e.eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two exponents))
  unfold gridEnd shellStart
  ipra_rw [show Γ ⊢[PRAAx] num 16 ≐ pw two (num 4) from by ipra_pow_eq]
  ipra_le! with [cover]

theorem clipped_zero (K T k : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] clippedStart K T k zero ≐ K := by
  have h : Γ ⊢[PRAAx] le one (num 16*T) := by ipra_pos with [hT]
  have room : Γ ⊢[PRAAx] le K (gridEnd K T) := by ipra_le! with [h] using [gridEnd]
  have read : Γ ⊢[PRAAx] shellStart K k zero ≐ K := by
    unfold shellStart
    ipra_pow_eq
  unfold clippedStart
  ipra_rw [read]
  exact Common.monus_monus_of_le room

theorem clipped_final (K k W : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] clippedStart K (pw W k) k (shellCount W) ≐ gridEnd K (pw W k) :=
  monus_eq_of_right_zero (final_shell_covers K k W hk)

private theorem shell_mono (K k g : PTm n) :
    Γ ⊢[PRAAx] le (shellStart K k g) (shellStart K k (succ g)) :=
  mul_le_mul_left K (pw_le_pw_exp Common.one_le_two (mul_le_mul_left k (le_succ_self g)))

theorem clipped_mono (K T k g : PTm n) :
    Γ ⊢[PRAAx] le (clippedStart K T k g) (clippedStart K T k (succ g)) :=
  monus_anti (monus_anti (shell_mono K k g))

theorem clipped_le_shell (K T k g : PTm n) :
    Γ ⊢[PRAAx] le (clippedStart K T k g) (shellStart K k g) := by
  let a := shellStart K k g
  let E := gridEnd K T
  ipra_cases (le_total a E) as [inside, outside]
  · exact le_congr (Common.monus_monus_of_le inside).eqSymm (.eqRefl _) (le_refl a)
  · exact le_congr (monus_eq_of_right_zero outside).eqSymm (.eqRefl _) outside

/-- Clipping the final shell can only reduce its scaled harmonic mass. -/
theorem clipped_mass_le (K T k F g : PTm n) :
    Γ ⊢[PRAAx] le (clippedMass K T k F g) (shellMass K k F g) := by
  let a := shellStart K k g
  let B := clippedStart K T k (succ g)
  let E := gridEnd K T
  ipra_cases (le_total a E) as [inside, outside]
  · have upto := DiophantineNumberTheory.FractionCount.monus_mono (c := one)
      (clipped_le_shell (Γ := le a E :: Γ) K T k (succ g))
    have prefixLe := le_trans (le_add_left (S (monus B one) F) _) (HarmonicUpper.block_lower F upto)
    unfold clippedMass shellMass
    ipra_rw [Common.monus_monus_of_le inside]
    exact DiophantineNumberTheory.FractionCount.monus_mono (c := S (monus a one) F) prefixLe
  · unfold clippedMass
    ipra_rw [monus_eq_of_right_zero outside, monus_eq_of_right_zero (le_trans outside (shell_mono K k g)),
      monus_self]
    exact zero_le (shellMass K k F g)

/-- A node in a nonempty clipped shell lies in the original shell, so it
satisfies the time-power comparison at the same address. -/
theorem original_shell_of_clipped (K T k g i : PTm n)
    (left : Γ ⊢[PRAAx] le (clippedStart K T k g) (K+i))
    (right : Γ ⊢[PRAAx] lt (K+i) (clippedStart K T k (succ g))) :
    Γ ⊢[PRAAx] le (shellStart K k g) (K+i) := by
  let a := shellStart K k g
  let E := gridEnd K T
  ipra_cases (le_total a E) as [inside, outside] with [left, right]
  · exact le_congr (Common.monus_monus_of_le inside) (.eqRefl _) left
  · ipra_rw [monus_eq_of_right_zero outside] at left
    exact le_lt_absurd _ left (lt_of_lt_of_le right (Common.monus_le_self E (monus E (shellStart K k (succ g)))))

#print axioms endpoint
#print axioms harmonic_factor
#print axioms harmonic_quotient_exact
#print axioms final_shell_covers
#print axioms clipped_mass_le
#print axioms original_shell_of_clipped

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorGrid
