import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFourierDephase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFejerUniqueness
import IPRADerivations.DiophantineNumberTheory.RungeProduct

/-! Each mode used by the finite Fejér synthesis is represented by
a signed half-integer coefficient inside the selected finite prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFejerModeAddress

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open LeanProofs.IPRA.DiophantineNumberTheory.RungeProduct (ad_of_eq_add ad_of_eq_add')
open CharacterAdditiveGram (frequency)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianRationalFiniteSum (sum_congr_bounded)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumJacobiFourierDephase (label)
open TerminalVacuumSignedPhaseAdd (remainder_nat)
open TerminalVacuumSignedPhaseMod (same_residue)
open TwistThetaCyclicFourierShift (coefficient)
open TwistThetaFejerPeriodizedSpectrum (pairFrequency)
open TwistThetaPeriodizedFourierFold (mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def signedMode (M t : PTm n) : ZT n := ⟨rem t M,quo t M⟩

/-- Both coordinates of a quadratic mode-pair address are below M,
hence their signed difference lies in the open prefix (-M,M). -/
theorem mode_bound (M t : PTm n) (hM : Γ ⊢[PRAAx] le one M) (ht : Γ ⊢[PRAAx] lt t (M*M)) :
    Γ ⊢[PRAAx] lt (zabs (signedMode M t)) M := by
  let a := quo t M
  let b := rem t M
  have pos := Common.pos_of_one_le hM
  have ha : Γ ⊢[PRAAx] lt a M := Division.quo_lt_of_lt_mul pos ht
  have hb : Γ ⊢[PRAAx] lt b M := (div_mod_at (x := t) pos).andE₂
  change Γ ⊢[PRAAx] lt (monus b a+monus a b) M
  refine .orE (le_total a b) ?_ ?_
  · have ab : le a b :: Γ ⊢[PRAAx] le a b := Prf.hyp0
    have eq := ad_of_eq_add (eq_add_of_le ab)
    exact lt_congr eq.eqSymm (.eqRefl _) (lt_of_le_of_lt (Common.monus_le_self b a) hb.wk)
  · have ab : le b a :: Γ ⊢[PRAAx] le b a := Prf.hyp0
    have eq := ad_of_eq_add' (eq_add_of_le ab)
    exact lt_congr eq.eqSymm (.eqRefl _) (lt_of_le_of_lt (Common.monus_le_self a b) ha.wk)

/-- The actual mode-pair frequency and the dephasing residue differ
only by full turns. -/
theorem residue (P M t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M)
    (small : Γ ⊢[PRAAx] le M P) :
    Γ ⊢[PRAAx] label P (signedMode M t) ≐ rem (pairFrequency P M t) P := by
  let a := quo t M
  let b := rem t M
  let y := pairFrequency P M t
  let k := signedMode M t
  have hb : Γ ⊢[PRAAx] le b P := le_trans (le_of_lt ((div_mod_at (x := t) (Common.pos_of_one_le hM)).andE₂)) small
  have split := eq_add_of_le hb
  have turns : Γ ⊢[PRAAx] ZT.eq (-k-ZT.ofNat y) (ZT.ofNat P*(-ZT.ofNat one)) := by
    apply ZT.derive
    simp only [ZT.toZ_sub,ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_ofNat]
    change -(𝔞 b-𝔞 a)-𝔞 (a+monus P b) = 𝔞 P*(-𝔞 one)
    have e := natEq split
    ipra_simps
    linear_combination e
  exact (same_residue P (-k) (ZT.ofNat y) _ hP turns).eqTrans (remainder_nat P y hP)

/-- Whole turns are inert in the literal cyclic coefficient, even
when the positive pair-frequency index is outside its first period. -/
theorem coefficient_mod (f : PTm 2) (p P a b x : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] rem a P ≐ rem b P) :
    Γ ⊢[PRAAx] coefficient f p P a x ≐ coefficient f p P b x := by
  let g := TwistThetaCyclicFourierShift.body f
  unfold coefficient
  refine qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_congr_bounded g g P (TwistThetaCyclicFourierShift.data p P a x)
    (TwistThetaCyclicFourierShift.data p P b x) ?_)
  ipra_enter [_i] with [hP,h] using [TwistThetaCyclicFourierShift.subst_data,rem]
  ipra_scope i sh Δ
  have changed : Δ ⊢[PRAAx] rem (sh a*i) (sh P) ≐ rem (sh b*i) (sh P) :=
    rem_mul_congr2 (Common.pos_of_one_le hP) h (.eqRefl (rem i (sh P)))
  have eq : Δ ⊢[PRAAx] mode (sh p) (sh P) (sh a) i ≐ mode (sh p) (sh P) (sh b) i := by
    unfold mode
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _,.eqRefl _,changed]
      using [subst_rootSample]
  exact (TwistThetaCyclicFourierShift.row_at f (sh p) (sh P) (sh a) (sh x) i).eqTrans
    ((qmul_congr eq (.eqRefl _)).eqTrans (TwistThetaCyclicFourierShift.row_at f (sh p) (sh P) (sh b) (sh x) i).eqSymm)

theorem coefficient_at_pair (f : PTm 2) (p P M t x : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (small : Γ ⊢[PRAAx] le M P) :
    Γ ⊢[PRAAx] coefficient f p P (pairFrequency P M t) x ≐ coefficient f p P (label P (signedMode M t)) x := by
  let a := pairFrequency P M t
  let r := label P (signedMode M t)
  have e := residue P M t hP hM small
  have fix := Division.rem_idempotent (x := a) (Common.pos_of_one_le hP)
  have h : Γ ⊢[PRAAx] rem a P ≐ rem r P :=
    fix.eqSymm.eqTrans (congrAp2 remF e.eqSymm (.eqRefl P))
  exact coefficient_mod f p P a r x hP h

#print axioms mode_bound
#print axioms coefficient_at_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFejerModeAddress
