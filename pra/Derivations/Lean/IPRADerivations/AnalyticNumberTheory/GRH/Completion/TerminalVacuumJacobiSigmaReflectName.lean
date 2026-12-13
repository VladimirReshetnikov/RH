import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNamedLattice

/-! The normalized Jacobi name is even at every rational grid address.
Its original dyadic observation schedule absorbs both boundary modes. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope)
open GaussianNameReciprocal (inverse_bound)
open GaussianRationalDistanceOrder (distance_radius_mono distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiCofinal (head)
open TerminalVacuumJacobiNormalizedCofinal (inverseCap cost cost_positive)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiOriginApartUniform (apart_at cap_positive)
open TerminalVacuumJacobiPointName (nameF data point_name name_at subst_data)
open TerminalVacuumJacobiScheduled (tail coefficient phase gaussian observation paid)
open TerminalVacuumJacobiWindow (window)
open TerminalVacuumJacobiSigmaReflectBound (reflection_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "C" => pw (num 3) (num 8)

private theorem reduced (p q N c d F : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le d c)
    (hF : Γ ⊢[PRAAx] le one F)
    (hour : Γ ⊢[PRAAx] le (two*c*(succ (head F)*succ (head F))) (unit q)) :
    Γ ⊢[PRAAx] distanceBounded (window p q N c d (succ (head F)) a b)
      (window p q N c d (succ (head F)) (-a) (-b)) one F := by
  let k := pred (succ (head F))
  have hk : Γ ⊢[PRAAx] le one k :=
    le_congr (.eqRefl _) (pred_succ _).eqSymm (Common.one_le_succ _)
  have hK : Γ ⊢[PRAAx] le two (succ (head F)) := by unfold head; ipra_le!
  have hJ : Γ ⊢[PRAAx] le (num 4*C*F) k := by
    apply le_congr (.eqRefl _) (pred_succ _).eqSymm
    unfold head
    ipra_le!
  have hS : Γ ⊢[PRAAx] le (num 4*C*F) (k*k) := le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul hJ hk)
  have fits : Γ ⊢[PRAAx] le (num 4*d*C*F) (one*(c*(k*k))) := by
    ipra_le sl (Common.mul_le_mul hc hS)
  exact distance_radius_mono _ _ _ _ _ _
    (Common.one_le_mul _ _ (le_trans hd hc) (Common.one_le_mul _ _ hk hk)) hF fits
    (reflection_distance p q N c d _ a b hN (le_trans hd hc) hd hK hour)

theorem observed (N d E : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] distanceBounded (observation N d E a b) (observation N d E (-a) (-b)) one E := by
  let p := phase N d E
  let q := gaussian N d E
  let r := coefficient N d E
  let F := cost d*E
  let R := inverseCap d
  let L := tail d E
  let z := normalizer p q (numerator d r) (denominator r) (succ L)
  have hF : Γ ⊢[PRAAx] le one F := Common.one_le_mul _ _ (cost_positive d) hE
  have hR : Γ ⊢[PRAAx] le one R := cap_positive d
  ipra_obtain ⟨row,_base,ph,gauss⟩ := paid (Γ := Γ) N d E
  have inv := inverse_bound z R hR (apart_at d r p q L hd ph gauss)
  have bounds := coefficient_range d r hd
  have cd : Γ ⊢[PRAAx] le (denominator r) (numerator d r) :=
    le_trans (by ipra_le!) bounds.andE₂.andE₁
  have raw := reduced p q N _ _ F a b hN bounds.andE₁ cd hF row.andE₂.andE₂.andE₂.andE₂
  have fits : Γ ⊢[PRAAx] le ((R*one)*E) (one*F) := by unfold R F cost; ipra_le!
  exact distance_radius_mono _ _ _ _ _ _ hF hE fits (distance_mul_left_one hF inv raw)

theorem even (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent nameF nameF (data N d a b) (data N d (-a) (-b)) := by
  refine equivalent_of_envelope _ _ _ _ one (point_name N d a b hN hd) (point_name N d _ _ hN hd) ?_
  unfold rawDiagonal
  ipra_enter with [hN,hd] using [subst_data,ZT.subst_neg]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  exact distance_congr (name_at j (sh N) (sh d) (w a) (w b)).eqSymm
    (name_at j (sh N) (sh d) (-(w a)) (-(w b))).eqSymm (.eqRefl _) (.eqRefl _)
    (observed (sh N) (sh d) (unit j) (w a) (w b) hN hd (unit_positive j))

#print axioms observed
#print axioms even

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectName
