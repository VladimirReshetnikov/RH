import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairWitness
import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugePair
import IPRADerivations.Combinatorics.WeightedTests.SpreadMixedProgram
import IPRADerivations.Combinatorics.WeightedTests.SpreadSameProgram

/-! # Pair gains for the computed rate programs

At even k the row stores half powers of the squared discriminant and
both squared gauges. The common denominator contributes its full kth
power to the gain in either program. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (Rates cleared_gain)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (gain raised_gain)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
  (mixedProgram mixedData mixed_e_at mixed_R_at sameProgram sameData sameProgram_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gainAt (r : Rates) (firstGauge secondGauge : PTm 2) (w x : PTm n) :=
  let a := inst2 r.d w x * inst2 r.e w x
  let R := inst2 r.R w x
  le (a*a) (R*R*(inst2 firstGauge w x*inst2 secondGauge w x))

ipra_subst gainAt

variable {d T rank firstGauge secondGauge : PTm 2} {config : PTm 1}
variable {w x b k f M C A v D G F t i e : PTm n}

theorem mixed_gain (cfg : Γ ⊢[PRAAx] inst1 config x ≐ mixedData b (k*f) M C A v)
    (hk : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (hd : Γ ⊢[PRAAx] inst2 d w x ≐ pw D (quo k two))
    (hT : Γ ⊢[PRAAx] inst2 T w x ≐ pw t k)
    (hi : Γ ⊢[PRAAx] inst2 rank w x ≐ i)
    (hG : Γ ⊢[PRAAx] inst2 firstGauge w x ≐ pw G (quo k two))
    (hF : Γ ⊢[PRAAx] inst2 secondGauge w x ≐ pw F (quo k two))
    (g : Γ ⊢[PRAAx] gain D G F t (pw M (i*f)) (pw two (i*f))) :
    Γ ⊢[PRAAx] gainAt (mixedProgram d T rank config) firstGauge secondGauge w x := by
  dsimp only [gainAt]
  ipra_rw [mixed_e_at d T rank w cfg,mixed_R_at d T rank w cfg,hT,hi,hG,hF]
  simp only [mixedProgram]
  ipra_rw [hd]
  exact raised_gain hk g

theorem same_gain (cfg : Γ ⊢[PRAAx] inst1 config x ≐ sameData (pw e k) v C)
    (hk : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (hd : Γ ⊢[PRAAx] inst2 d w x ≐ pw D (quo k two))
    (hT : Γ ⊢[PRAAx] inst2 T w x ≐ pw t k)
    (hG : Γ ⊢[PRAAx] inst2 firstGauge w x ≐ pw G (quo k two))
    (hF : Γ ⊢[PRAAx] inst2 secondGauge w x ≐ pw F (quo k two))
    (g : Γ ⊢[PRAAx] gain D G F t e one) :
    Γ ⊢[PRAAx] gainAt (sameProgram d T config) firstGauge secondGauge w x := by
  have read := sameProgram_at d T w cfg
  dsimp only [gainAt]
  ipra_rw [read.andE₁,read.andE₂.andE₁,hT,hG,hF]
  simp only [sameProgram]
  ipra_rw [hd]
  exact le_congr (.eqRefl _) (by ipra_pow_eq) (cleared_gain hk g)

theorem matchesPair_of_gain {p : PairData} {H B s P J j m : PTm n}
    (hw : Γ ⊢[PRAAx] lt w J) (ho : Γ ⊢[PRAAx] inst2 p.out w x ≐ i)
    (hj : Γ ⊢[PRAAx] inst2 p.piece w x ≐ j)
    (hl : Γ ⊢[PRAAx] inst2 p.left w x ≐ k) (hr : Γ ⊢[PRAAx] inst2 p.right w x ≐ m)
    (g : Γ ⊢[PRAAx] gainAt p.rates p.firstGauge p.secondGauge w x)
    (ha : Γ ⊢[PRAAx] sizeTest H A s P (inst2 p.firstGauge w x)
      (inst2 p.rates.v w x) t (inst2 p.rates.u w x))
    (hb : Γ ⊢[PRAAx] sizeTest H B s P (inst2 p.secondGauge w x)
      (inst2 p.rates.v w x) t (inst2 p.rates.u w x)) :
    Γ ⊢[PRAAx] p.matchesPair H A B s P t J x i j k m w :=
  .andI hw (.andI ho (.andI hj (.andI hl (.andI hr (.andI g (.andI ha hb))))))

#print axioms mixed_gain
#print axioms same_gain
#print axioms matchesPair_of_gain

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
