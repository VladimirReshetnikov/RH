import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiScaleSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindowScale

/-! The origin-normalized Jacobi value and derivative names agree
under any positive common refinement of the rational coordinates and
the damping horizon. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNameScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameEquivalence (diagonalEquivalent crossEquivalent diagonal_to_cross)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (coefficient_range numerator denominator)
open TerminalVacuumJacobiCoordinateScale (scaled signed_scale)
open TerminalVacuumJacobiGaugeNameQuotient (valueAccuracy value_against_name)
open TerminalVacuumJacobiJointQuotientSchedule (schedule paid)
open TerminalVacuumJacobiNamedSignedQuotient (against_name)
open TerminalVacuumJacobiScaleSchedule (value_ready derivative_ready)
open TerminalVacuumJacobiWindowScale (value_scale derivative_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scaled {k : ℕ} (σ : Fin n → PTm k) (m : PTm n) (a : ZT n) :
    (scaled m a).subst σ = scaled (Syn.subst σ m) (a.subst σ) := by
  simp only [scaled, ZT.subst, PTm.subst_mul]

private theorem grow (m X : PTm n) (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx] le X (m*X) :=
  le_congr (one_mul X) (.eqRefl _) (mul_le_mul_right X hm)

private theorem lifted_band (m N B : PTm n) (b : ZT n) (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) :
    Γ ⊢[PRAAx] le (zabs (scaled m b)) ((m*N)*B) := by
  have e := (zabs_congr (ZT.toZ_eq (signed_scale (Γ := Γ) m b))).eqTrans (zabs_scale m b)
  exact le_congr e.eqSymm (mul_assoc _ _ _).eqSymm (mul_le_mul_left m band)

private theorem value_at (j m N d H : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 TerminalVacuumJacobiGaugeValueName.nameF j (TerminalVacuumJacobiGaugeValueName.data (m*N) d (m*H) (scaled m a) (scaled m b)))
      (ap2 TerminalVacuumJacobiGaugeValueName.nameF j (TerminalVacuumJacobiGaugeValueName.data N d H a b))
      two (unit j) := by
  let E := unit j
  let S := schedule (m*N) d (m*H) zero one E
  let K := succ S.lastMode
  let r := S.coefficient
  have hN' := Common.one_le_mul _ _ hm hN
  have hE := unit_positive (Γ := Γ) j
  have observations := (paid (Γ := Γ) (m*N) d (m*H) zero one E).andE₁
  have reduced : Γ ⊢[PRAAx] le E (valueAccuracy one E) := by unfold valueAccuracy; ipra_le!
  have big := TerminalVacuumJacobiGaugeValueSchedule.ready_mono S.phase S.radial S.originPhase S.originRadial r
    (m*N) d (m*H) K S.originIndex E (valueAccuracy one E) reduced observations
  have small := value_ready S.phase S.radial S.originPhase S.originRadial r N (m*N) d H (m*H) S.originIndex K E
    (grow m N hm) (grow m H hm) big
  have near := value_against_name S.phase S.radial S.originPhase S.originRadial (m*N) d r (m*H) K S.originIndex E j
    (scaled m a) (scaled m b) hN' hd hE (le_refl E) big
  have far := value_against_name S.phase S.radial S.originPhase S.originRadial N d r H K S.originIndex E j
    a b hN hd hE (le_refl E) small
  have eq := value_scale S.phase S.radial S.originPhase S.originRadial m N (numerator d r) (denominator r) H K S.originIndex a b hm hN
    (coefficient_range d r hd).andE₁
  have common := distance_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _) near
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ E hE (distance_symmetric _ _ _ _ hE common) far)

private theorem derivative_at (j m N d H B : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 TerminalVacuumJacobiDerivativeName.nameF j
        (TerminalVacuumJacobiDerivativeName.data (m*N) d (m*H) B (scaled m a) (scaled m b)))
      (ap2 TerminalVacuumJacobiDerivativeName.nameF j (TerminalVacuumJacobiDerivativeName.data N d H B a b))
      two (unit j) := by
  let E := unit j
  let S := schedule (m*N) d (m*H) B one E
  let K := succ S.lastMode
  let r := S.coefficient
  have hN' := Common.one_le_mul _ _ hm hN
  have hE := unit_positive (Γ := Γ) j
  have big := (paid (Γ := Γ) (m*N) d (m*H) B one E).andE₂.andE₁
  have small := derivative_ready S.phase S.radial S.originPhase S.originRadial r N (m*N) d H (m*H) B S.originIndex K E
    (grow m N hm) (grow m H hm) big
  have near := against_name S.phase S.radial S.originPhase S.originRadial r (m*N) d (m*H) B K S.originIndex E j
    (scaled m a) (scaled m b) hN' hd (lifted_band m N B b band) hE (le_refl E) big
  have far := against_name S.phase S.radial S.originPhase S.originRadial r N d H B K S.originIndex E j
    a b hN hd band hE (le_refl E) small
  have eq := derivative_scale S.phase S.radial S.originPhase S.originRadial r m N d H K S.originIndex a b hm hN
    (coefficient_range d r hd).andE₁
  have common := distance_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _) near
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ E hE (distance_symmetric _ _ _ _ hE common) far)

/-- The value is the same native Gaussian point at all independently
clocked observations of a common rational refinement. -/
theorem value (m N d H : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent TerminalVacuumJacobiGaugeValueName.nameF TerminalVacuumJacobiGaugeValueName.nameF
      (TerminalVacuumJacobiGaugeValueName.data (m*N) d (m*H) (scaled m a) (scaled m b))
      (TerminalVacuumJacobiGaugeValueName.data N d H a b) := by
  apply diagonal_to_cross _ _ _ _
    (TerminalVacuumJacobiGaugeValueName.point_name (m*N) d (m*H) (scaled m a) (scaled m b) (Common.one_le_mul _ _ hm hN) hd)
    (TerminalVacuumJacobiGaugeValueName.point_name N d H a b hN hd)
  unfold diagonalEquivalent
  ipra_enter with [hm,hN,hd] using [TerminalVacuumJacobiGaugeValueName.subst_data,subst_scaled]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  exact value_at j (sh m) (sh N) (sh d) (sh H) (w a) (w b) hm hN hd

/-- The derivative gives the same native Gaussian point when the
signed coordinate representation and damping horizon are refined. -/
theorem derivative (m N d H B : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) :
    Γ ⊢[PRAAx] crossEquivalent TerminalVacuumJacobiDerivativeName.nameF TerminalVacuumJacobiDerivativeName.nameF
      (TerminalVacuumJacobiDerivativeName.data (m*N) d (m*H) B (scaled m a) (scaled m b))
      (TerminalVacuumJacobiDerivativeName.data N d H B a b) := by
  apply diagonal_to_cross _ _ _ _
    (TerminalVacuumJacobiDerivativeName.point_name (m*N) d (m*H) B (scaled m a) (scaled m b)
      (Common.one_le_mul _ _ hm hN) hd (lifted_band m N B b band))
    (TerminalVacuumJacobiDerivativeName.point_name N d H B a b hN hd band)
  unfold diagonalEquivalent
  ipra_enter with [hm,hN,hd,band] using [TerminalVacuumJacobiDerivativeName.subst_data,subst_scaled]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  exact derivative_at j (sh m) (sh N) (sh d) (sh H) (sh B) (w a) (w b) hm hN hd band

#print axioms value
#print axioms derivative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNameScale
