import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDyadicQuadrature
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexClockRescale
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Foundations.DyadicNames
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Foundations.PowerTactics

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
open LeanProofs.IPRA.Foundations.DyadicNames (monus_anti)
open TwistThetaDyadicQuadrature (shellStart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def meshFactor (T N : PTm n) : PTm n := pw two (num 24)*T*T*pw (succ N) (num 4)
def gridEnd (K T : PTm n) : PTm n := num 16*T*K
def panelCount (K T : PTm n) : PTm n := monus (num 16*T) one*K
def shellCount (W : PTm n) : PTm n := num 4+binaryLength W
def clippedStart (K T k g : PTm n) : PTm n :=
  monus (gridEnd K T) (monus (gridEnd K T) (shellStart K k g))

ipra_subst meshFactor
ipra_subst gridEnd
ipra_subst panelCount
ipra_subst shellCount
ipra_subst clippedStart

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
    (hi : Γ ⊢[PRAAx] lt i (panelCount K T)) : Γ ⊢[PRAAx] lt (K+i) (gridEnd K T) :=
  lt_congr (.eqRefl _) (endpoint K T hT)
    (le_congr (add_succ K i) (.eqRefl _) (add_le_add_left K hi))

/-- The harmonic factor (1/(K+i)) is exactly the step divided by the node. -/
theorem harmonic_factor (K T i : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] multiply (fraction one (K+i)) (fraction (K+i) (T*K)) ≐ fraction one (T*K) := by
  have hNode : Γ ⊢[PRAAx] le one (K+i) := by ipra_pos with [hK]
  have hMesh : Γ ⊢[PRAAx] le one (T*K) := by ipra_pos with [hK,hT]
  have reorder : Γ ⊢[PRAAx] fraction (one*(K+i)) ((K+i)*(T*K)) ≐ fraction (one*(K+i)) ((T*K)*(K+i)) := by
    ipra_congr (fraction (var 0) (var 1) : PTm 2) with [.eqRefl _, mul_comm (K+i) (T*K)]
  exact (RationalNonnegativePowers.fraction_multiply one (K+i) (K+i) (T*K) hNode hMesh).eqTrans
    (reorder.eqTrans (RationalConvexClockRescale.fraction_rescale one (T*K) (K+i) hMesh hNode))

theorem final_shell_covers (K k W : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (gridEnd K (pw W k)) (shellStart K k (shellCount W)) := by
  let b := binaryLength W
  have hb := (binary_length_correct (Γ := Γ) W).andE₁
  have p := pw_le_pw k hb
  have e : Γ ⊢[PRAAx] pw two (num 4)*pw (pw two b) k ≐ pw two (num 4+k*b) := by ipra_pow_eq
  have h4 : Γ ⊢[PRAAx] le (num 4) (k*num 4) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (num 4) hk)
  have exponents : Γ ⊢[PRAAx] le (num 4+k*b) (k*shellCount W) :=
    le_congr (.eqRefl _) (by unfold shellCount; dsimp only [b]; ipra_ring)
      (add_le_add₂ h4 (le_refl _))
  have cover := le_trans (mul_le_mul_left (pw two (num 4)) p)
    (le_congr e.eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two exponents))
  unfold gridEnd shellStart
  refine le_congr ?_ (mul_comm _ _) (mul_le_mul_right K cover)
  have four : Γ ⊢[PRAAx] pw two (num 4) ≐ num 16 := by ipra_pow_eq
  exact congrMul (congrMul four (.eqRefl (pw W k))) (.eqRefl K)

theorem clipped_zero (K T k : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] clippedStart K T k zero ≐ K := by
  have h : Γ ⊢[PRAAx] le one (num 16*T) := by ipra_pos with [hT]
  have room : Γ ⊢[PRAAx] le K (gridEnd K T) :=
    le_congr (one_mul K) (.eqRefl _) (mul_le_mul_right K h)
  have read : Γ ⊢[PRAAx] shellStart K k zero ≐ K := by
    unfold shellStart
    ipra_pow_eq
  unfold clippedStart
  exact (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) read)).eqTrans (Common.monus_monus_of_le room)

theorem clipped_final (K k W : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] clippedStart K (pw W k) k (shellCount W) ≐ gridEnd K (pw W k) :=
  monus_eq_of_right_zero (final_shell_covers K k W hk)

theorem clipped_mono (K T k g : PTm n) :
    Γ ⊢[PRAAx] le (clippedStart K T k g) (clippedStart K T k (succ g)) := by
  have exp : Γ ⊢[PRAAx] le (k*g) (k*succ g) := mul_le_mul_left k (le_succ_self g)
  exact monus_anti (monus_anti (mul_le_mul_left K (pw_le_pw_exp Common.one_le_two exp)))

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
  · have atEnd : _ ⊢[PRAAx] clippedStart K T k g ≐ E := monus_eq_of_right_zero outside
    have endLe := le_congr atEnd (.eqRefl _) left
    have before := lt_of_lt_of_le right (Common.monus_le_self E (monus E (shellStart K k (succ g))))
    exact le_lt_absurd _ endLe before

#print axioms endpoint
#print axioms harmonic_factor
#print axioms final_shell_covers
#print axioms original_shell_of_clipped

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorGrid
