import IPRADerivations.Algebra.DividedPowers.FifthSeparation
import IPRADerivations.Algebra.DividedPowers.FifthCycle

/-! # Return the fifth-root tests to the embedded calculus

Choose the first power of the lifted element as its normalized
representative. The three tests share this representative. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def fifthWitness (q F R S X Y Z j N : PTm n) :=
  coeffPower q F R S (fifthLift q F R S X Y Z j N) (num 1)
omit [Coefficients] [ModularCoefficients] in
ipra_subst fifthWitness [subst_coeffPower,subst_fifthLift]

def fifthTests (q F R S W j : PTm n) :=
  let U := coeffUnit q F R S
  let M := coeffMul q F R S
  (M U W ≐ W) ⋏ (coeffPower q F R S W (num 5) ≐ U) ⋏ (fifthCycle q F R S W ≐ coeffZero q F) ⋏
    (M (fifthGap q F R S W) (fifthGapInverse q F R S W j) ≐ U)
omit [Coefficients] [ModularCoefficients] in
ipra_subst fifthTests [subst_coeffUnit,subst_coeffMul,subst_coeffPower,subst_coeffZero,
  subst_fifthCycle,subst_fifthGap,subst_fifthGapInverse]

theorem fifth_witness (X Y Z j N l : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (five : Γ ⊢[PRAAx] rem (l * num 5) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F)
    (hx : 2 * constantTable c X ^ 8 = -3)
    (hy : constantTable c Y ^ 2 = constantTable c X - 1)
    (hz : constantTable c Z ^ 2 = constantTable c Y - 1) :
    let W := fifthWitness c.q c.F c.R c.S X Y Z j N
    Γ ⊢[PRAAx] fifthTests c.q c.F c.R c.S W l := by
  intro W
  have fixed : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) W ≐ W :=
    coeff_power_unit _ _ _ _ _ _ c.hq c.hF c.hR
  have h : let w := constantTable c W
      1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0 := by
    dsimp only [W,fifthWitness]
    rw [constant_table_power_num,_root_.pow_one]
    exact fifth_lift c X Y Z j N odd inv nil hx hy hz
  exact .andI fixed (.andI (fifth_power c W hn h) (.andI (fifth_cycle c W hn fixed h)
    (fifth_separation c W l hn fixed five h)))

#print axioms fifth_witness

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
