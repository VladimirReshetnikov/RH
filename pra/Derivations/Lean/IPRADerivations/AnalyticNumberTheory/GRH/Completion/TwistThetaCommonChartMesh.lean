import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonInterval
import IPRADerivations.Core.BinderTactics

/-! The detector refinement and the Euler-divisible right mesh share
an exact denominator and even inverse-index column cut points. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonChartMesh

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (positive_product)
open LeanProofs.IPRA.Analysis.Products (fact)
open Primes (fact_pos dvd_fact)
open TwistThetaDetectorGrid (panelCount meshFactor)
open TwistThetaRightCommonInterval (fineStart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplier (demand eulerMesh : PTm n) : PTm n := succ demand*eulerMesh

def rightMesh (T K demand eulerMesh : PTm n) : PTm n :=
  two*(T*K)*multiplier demand eulerMesh

def detectorRefinement (C E demand eulerMesh : PTm n) : PTm n :=
  two*(E*fact C)*multiplier demand eulerMesh

def denominator (C E T K demand eulerMesh : PTm n) : PTm n :=
  (T*K)*detectorRefinement C E demand eulerMesh

def halfColumnCut (C E T K demand eulerMesh k : PTm n) : PTm n :=
  ((T*K)*E)*quo (fact C) (succ k)*multiplier demand eulerMesh

ipra_subst multiplier
ipra_subst rightMesh
ipra_subst detectorRefinement [fact]
ipra_subst denominator

theorem right_mesh_euler_multiple (T K demand eulerMesh : PTm n) :
    Γ ⊢[PRAAx] rightMesh T K demand eulerMesh ≐ (two*(T*K)*succ demand)*eulerMesh := by
  dsimp only [rightMesh, multiplier]
  ipra_ring

theorem right_mesh_paid (T K demand eulerMesh : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K) (hEuler : Γ ⊢[PRAAx] le one eulerMesh) :
    Γ ⊢[PRAAx] le demand (rightMesh T K demand eulerMesh) ⋏ le one (rightMesh T K demand eulerMesh) := by
  let W := rightMesh T K demand eulerMesh
  have factor : Γ ⊢[PRAAx] le one (two*(T*K)*eulerMesh) := by ipra_pos with [hT, hK, hEuler]
  have lower : Γ ⊢[PRAAx] le (succ demand) W :=
    le_congr (one_mul _) (by dsimp only [W, rightMesh, multiplier]; ipra_ring) (mul_le_mul_right (succ demand) factor)
  exact .andI (le_trans (le_succ_self demand) lower) (le_trans (Common.one_le_succ demand) lower)

theorem detector_refinement_positive (C E demand eulerMesh : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hEuler : Γ ⊢[PRAAx] le one eulerMesh) :
    Γ ⊢[PRAAx] le one (detectorRefinement C E demand eulerMesh) := by
  have hFact := Common.one_le_of_pos (fact_pos (Γ := Γ) C)
  ipra_pos with [hE, hFact, hEuler] using [detectorRefinement, multiplier]

theorem common_denominator (C E T K demand eulerMesh : PTm n) : Γ ⊢[PRAAx]
    E*fineStart C (rightMesh T K demand eulerMesh) ≐ denominator C E T K demand eulerMesh := by
  dsimp only [fineStart, rightMesh, denominator, detectorRefinement, multiplier]
  ipra_ring

theorem common_denominator_positive (C E T K demand eulerMesh : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le one T)
    (hK : Γ ⊢[PRAAx] le one K) (hEuler : Γ ⊢[PRAAx] le one eulerMesh) :
    Γ ⊢[PRAAx] le one (denominator C E T K demand eulerMesh) :=
  positive_product _ _ (positive_product T K hT hK) (detector_refinement_positive C E demand eulerMesh hE hEuler)

/-- The right column division at time 1/(k+1) is exact, and each of its
two equal halves has a computable integer length. -/
theorem even_column_cut (C E T K demand eulerMesh k : PTm n) (hk : Γ ⊢[PRAAx] lt k C) :
    let V := denominator C E T K demand eulerMesh
    let J := halfColumnCut C E T K demand eulerMesh k
    Γ ⊢[PRAAx] (succ k*(two*J) ≐ V) ⋏ (quo V (succ k) ≐ two*J) := by
  intro V J
  let F := (T*K)*E
  let M := multiplier demand eulerMesh
  let q := quo (fact C) (succ k)
  have divides := eq_of_dvd (dvd_fact hk)
  have scale : Γ ⊢[PRAAx] succ k*(two*J) ≐ (succ k*q)*(two*F*M) := by
    dsimp only [J, halfColumnCut, q, F, M]
    ipra_ring
  have chart : Γ ⊢[PRAAx] fact C*(two*F*M) ≐ V := by
    dsimp only [V, denominator, detectorRefinement, F, M]
    ipra_ring
  have cut := scale.eqTrans ((congrMul divides.eqSymm (.eqRefl _)).eqTrans chart)
  exact .andI cut (Division.quo_eq_mul (.eqRefl (succ k)) cut.eqSymm)

/-- The detector still starts at time 1/T and its complete refined
compact panel sequence ends at time 16 on the shared right mesh. -/
theorem common_detector_endpoints (C E T K demand eulerMesh : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) :
    let R := detectorRefinement C E demand eulerMesh
    let V := denominator C E T K demand eulerMesh
    Γ ⊢[PRAAx] (T*(K*R) ≐ V) ⋏ (K*R+R*panelCount K T ≐ num 16*V) := by
  intro R V
  have start : Γ ⊢[PRAAx] T*(K*R) ≐ V := by
    dsimp only [V, denominator, R]
    ipra_ring
  have positive : Γ ⊢[PRAAx] le one (num 16*T) := by ipra_pos with [hT]
  have width := eq_add_of_le positive
  have read : Γ ⊢[PRAAx] K*R+R*panelCount K T ≐
      (one+monus (num 16*T) one)*(K*R) := by
    dsimp only [panelCount]
    ipra_ring
  have finish : Γ ⊢[PRAAx] (num 16*T)*(K*R) ≐ num 16*V :=
    (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) start)
  exact .andI start (read.eqTrans ((congrMul width.eqSymm (.eqRefl _)).eqTrans finish))

#print axioms right_mesh_paid
#print axioms common_denominator
#print axioms even_column_cut
#print axioms common_detector_endpoints

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonChartMesh
