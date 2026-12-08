import IPRADerivations.Analysis.Barnes.FunctionalEquations.Hyperfactorial.Recurrence.GaussianBarnesCanonicalHyperfactorialBarnesStep
import IPRADerivations.Analysis.Barnes.FunctionalEquations.Hyperfactorial.Recurrence.GaussianBarnesCanonicalHyperfactorialRecurrence
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The half-step of the original four-factor Barnes product

For the positive rational argument `z = A/(2B)`, the four retained
Barnes factors give `P₂(z) = (G(z) G(z+1)) G(z+1/2)²`. Exact named
algebra and the original pole-free Barnes recurrence prove the cleared
half-step `P₂(z+1/2) = P₂(z) Gamma(z) Gamma(z+1/2)`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalDuplicationShift

open_ipra
open GaussianBarnesCanonicalHyperfactorial (barnesData barnes_regular)
open GaussianBarnesCanonicalHyperfactorialBarnesStep (denominator_step)
open GaussianBarnesCanonicalHyperfactorialPowerStep (gammaPowerF gammaPowerData gamma_power_regular)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCompactCutoffAlignment (cross_data_congr)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl)
open GaussianRationalHorner (positive_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "G" => GaussianBarnesCanonicalValue.nameF
local notation "L" => gammaPowerF
local notation "M" => multiplyF
local notation "Md" => multiplyData

abbrev pairF : PR 2 := M G G
abbrev nameF : PR 2 := M pairF pairF
abbrev gammaPairF : PR 2 := M L L
abbrev shiftF : PR 2 := M nameF gammaPairF

def data (A B : PTm n) : PTm n :=
  let D := two*B
  let a := barnesData A D
  let b := barnesData (A+B) D
  let c := barnesData (A+D) D
  Md pairF pairF (Md G G a c) (Md G G b b)

def gammaPairData (A B : PTm n) : PTm n :=
  Md L L (gammaPowerData A (two*B)) (gammaPowerData (A+B) (two*B))

def shiftData (A B : PTm n) : PTm n := Md nameF gammaPairF (data A B) (gammaPairData A B)

theorem regular (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] pointCN nameF (data A B) := by
  have hD := positive_product two B (le_succ_self one) hB
  have ha := barnes_regular A (two*B) hD
  have hb := barnes_regular (A+B) (two*B) hD
  have hc := barnes_regular (A+two*B) (two*B) hD
  exact multiply_fast _ _ _ _ (multiply_fast _ _ _ _ ha hc) (multiply_fast _ _ _ _ hb hb)

theorem half_step (A B : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent nameF shiftF (data (A+B) B) (shiftData A B) := by
  let D := two*B
  have hD : Γ ⊢[PRAAx] le one D := positive_product two B (le_succ_self one) hB
  have hB' := le_trans hA (le_add_right A B)
  have hc := barnes_regular (A+D) D hD
  have eq : Γ ⊢[PRAAx] (A+B)+B ≐ A+D := by dsimp [D]; ipra_ring
  have middle : Γ ⊢[PRAAx] barnesData ((A+B)+B) D ≐ barnesData (A+D) D := by
    ipra_congr (barnesData (var 0) (var 1) : PTm 2) with [eq, .eqRefl D]
  have hmid : Γ ⊢[PRAAx] crossEquivalent G G (barnesData ((A+B)+B) D) (barnesData (A+D) D) :=
    cross_data_congr G G _ _ _ _ middle.eqSymm (.eqRefl _) (cross_refl G _ hc)
  have ha := barnes_regular A D hD
  have hb := barnes_regular (A+B) D hD
  have hbb := barnes_regular ((A+B)+B) D hD
  have hd := barnes_regular ((A+B)+D) D hD
  have hag := gamma_power_regular A D hA hD
  have hbg := gamma_power_regular (A+B) D hB' hD
  have exA := denominator_step A D hA hD
  have exB := denominator_step (A+B) D hB' hD
  dsimp only [data, shiftData, gammaPairData]
  ipra_name_ring with [hmid, exA, exB, ha, hb, hbb, hc, hd, hag, hbg]

theorem actual_Barnes_duplication_four_factor_half_step_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (let A := var 0; let B := var 1
       le one A ⟶ le one B ⟶ crossEquivalent nameF shiftF (data (A+B) B) (shiftData A B)) :=
  closeUniv 2 (.impI (.impI (half_step _ _ Prf.hyp0.wk Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalDuplicationShift
