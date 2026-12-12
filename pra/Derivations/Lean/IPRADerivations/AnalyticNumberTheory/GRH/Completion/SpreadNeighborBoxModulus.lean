import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxQuadratic

/-! Compute one modulus for all components of a trace system
on a centered box. A sum of coefficient magnitudes and target
magnitudes suffices, with the former multiplied by R². -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical canonical_congr)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_canonical)
open SpreadNeighborScalar (plus subst_plus minus subst_minus residue subst_residue)
open SpreadNeighborSquareShell (value trace subst_trace)
open SpreadNeighborIntegral (integer integral subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def target (z : PTm n) := z ≐ signed (plus z) (minus z)

def system (T V : PTm 2) (M N x : PTm n) :=
  lt zero N ⋏ Fm.all (lt (var 0) (Syn.shift M) ⟶
    integral (trace T (var 0) (Syn.shift x)) (Syn.shift N) ⋏ target (inst2 V (var 0) (Syn.shift x)))

def charge (T V : PTm 2) (N R j x : PTm n) :=
  budget (trace T j x) N R + magnitude (inst2 V j x)

def chargeBody (T V : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  charge T V (fstT d) (sndT d) (var 0) (sndT (var 1))

def modulus (T V : PTm 2) (M N R x : PTm n) :=
  two + ap2 (sumF (chargeBody T V)) M (pairT (pairT N R) x)

ipra_subst target [subst_signed,subst_plus,subst_minus]
ipra_subst system [Syn.shift_subst,Syn.subst_shift,subst_target,subst_integral,subst_trace]
ipra_subst charge [subst_budget,subst_trace,subst_magnitude]
ipra_subst modulus

variable {T V : PTm 2} {M N j x z : PTm n}

theorem target_input (h : Γ ⊢[PRAAx] target z) : Γ ⊢[PRAAx] integer z ⋏ canonical z := by
  have hc := canonical_congr h (signed_canonical _ _)
  exact .andI ((GaussianTranslatedNonconstant.recode_eq _ hc).eqTrans h) hc

theorem charge_at (T V : PTm 2) (N R j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (chargeBody T V) j (pairT (pairT N R) x) ≐ charge T V N R j x := by
  ipra_eval [chargeBody,subst_charge]

theorem room (T V : PTm 2) (N R x : PTm n) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] lt (charge T V N R j x) (modulus T V M N R x) := by
  have e := le_congr (charge_at T V N R _ x) (.eqRefl _) (term_le_sum _ hj)
  unfold modulus
  ipra_le sl e + 1

theorem system_at (h : Γ ⊢[PRAAx] system T V M N x) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] integral (trace T j x) N ⋏ target (inst2 V j x) := by
  ipra_elim h.andE₂ at j with [hj] using [subst_integral,subst_target,subst_trace]

theorem detected_at (R w : PTm n) (h : Γ ⊢[PRAAx] system T V M N x) (hj : Γ ⊢[PRAAx] lt j M) :
    let D := modulus T V M N R x
    (Γ ⊢[PRAAx] rem (quadratic (trace T j x) N R D w) D ≐ rem (residue (inst2 V j x) D) D) →
    (Γ ⊢[PRAAx] value T j N (vector R N w) x ≐ inst2 V j x) := by
  intro D e
  have u := system_at h hj
  have a := target_input u.andE₂
  exact detected _ _ u.andE₁ (le_add_right _ _) h.andE₁ a.andE₁ a.andE₂ (room T V N R x hj) e

#print axioms detected_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
