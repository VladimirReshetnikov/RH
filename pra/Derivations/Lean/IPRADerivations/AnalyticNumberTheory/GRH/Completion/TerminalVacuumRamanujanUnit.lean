import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanTrace
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! The signed cyclotomic trace is independent of the choice of
primitive root. The exponent multiplier for a different primitive
root is coprime to the conductor, and every active divisor mask is
unchanged under that multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanUnit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_dvd_left dvd_mul' dvd_of_eq' gauss)
open CharacterRootObservation (rootSample)
open CharacterRootSeparation (root_sample_lower separationDenominator separationPrecision)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (qone)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qsub_congr)
open JacobiCoprimeMobius (coefficient)
open TerminalVacuumRamanujanCycle (amount fitting_divisor)
open TerminalVacuumRamanujanMobius (trace)
open TerminalVacuumRamanujanSchedule (phase errorBits paid)
open TerminalVacuumRamanujanTrace (contribution part part_at mobius coefficient_zero_index coefficient_nondivisor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] private theorem subst_gcd {l : ℕ} (σ : Fin n → PTm l) (a b : PTm n) :
    Syn.subst σ (gcd a b) = gcd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gcd,subst_ex2,PTm.subst_succ]

private theorem mask_mul_unit (F P a k : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (divides : Γ ⊢[PRAAx] dvd F P) (unitAct : Γ ⊢[PRAAx] gcd P a ≐ one) :
    Γ ⊢[PRAAx] eqb (rem (a*k) F) zero ≐ eqb (rem k F) zero := by
  have pos := Common.pos_of_one_le hF
  have coprime := coprime_dvd_left pos divides unitAct
  refine .orE (eq_or_ne (rem k F) zero) ?_ ?_
  · have hit : dvd F k :: Γ ⊢[PRAAx] dvd F k := Prf.hyp0
    have scaled := dvd_congr (mul_comm k a) (dvd_mul' pos.wk a hit)
    exact (eqb_of_eq scaled).eqTrans (eqb_of_eq hit).eqSymm
  · let Δ := neg (dvd F k) :: Γ
    have miss : Δ ⊢[PRAAx] neg (dvd F k) := Prf.hyp0
    have scaled : Δ ⊢[PRAAx] neg (dvd F (a*k)) :=
      .impI (miss.wk.impE (gauss pos.wk.wk coprime.wk.wk Prf.hyp0))
    exact (eqb_of_ne scaled).eqTrans (eqb_of_ne miss).eqSymm

private theorem contribution_mul_unit (side : Bool) (P a k d : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (unitAct : Γ ⊢[PRAAx] gcd P a ≐ one) :
    Γ ⊢[PRAAx] contribution side P (a*k) d ≐ contribution side P k d := by
  let w := coefficient (mobius side) P d
  let F := quo P d
  have vanish {Δ : List (Fm PTm n)} (hz : Δ ⊢[PRAAx] w ≐ zero) :
      Δ ⊢[PRAAx] contribution side P (a*k) d ≐ contribution side P k d :=
    ((congrMul hz (.eqRefl (amount F (a*k)))).eqTrans (zero_mul _)).eqTrans
      ((congrMul hz (.eqRefl (amount F k))).eqTrans (zero_mul _)).eqSymm
  refine .orE (zero_or_succ d) ?_ ?_
  · exact vanish (coefficient_zero_index side P d Prf.hyp0)
  · let Δ := (d ≐ succ (pred d)) :: Γ
    have hd : Δ ⊢[PRAAx] le one d := Order.zero_lt_of_eq_succ Prf.hyp0
    refine .orE (eq_or_ne (rem P d) zero) ?_ ?_
    · have live : dvd d P :: Δ ⊢[PRAAx] dvd d P := Prf.hyp0
      have fits := fitting_divisor P d hP.wk.wk hd.wk live
      have stored := dvd_of_eq' (Common.pos_of_one_le fits.andE₁)
        (fits.andE₂.andE₂.eqTrans (mul_comm d F))
      exact congrMul (.eqRefl w) (congrMul (.eqRefl F)
        (mask_mul_unit F P a k fits.andE₁ stored unitAct.wk.wk))
    · exact vanish (coefficient_nondivisor side P d Prf.hyp0)

/-- Each of the two integer Möbius contributions is unchanged,
including for a conductor of one. -/
theorem part_mul_unit (side : Bool) (P a k : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (unitAct : Γ ⊢[PRAAx] gcd P a ≐ one) :
    Γ ⊢[PRAAx] part side P (a*k) ≐ part side P k := by
  let S (v : PTm n) := Syn.shift v
  have moved : Γ.map Fm.shift ⊢[PRAAx] gcd (S P) (S a) ≐ one := by
    simpa only [S,Fm.shift,Fm.subst_eq,Syn.shift,subst_gcd,one,PTm.subst_succ,PTm.subst_zero] using unitAct.shift
  unfold part
  apply sum_congr_bounded
  ipra_enter [_hi] with [hP] using [one]
  let d : PTm (n+1) := var 0
  exact (part_at side (S P) (S a*S k) d).eqTrans
    ((contribution_mul_unit side (S P) (S a) (S k) d hP moved.wk).eqTrans (part_at side (S P) (S k) d).eqSymm)

/-- A sampled trace at any primitive-root phase convention approaches
the same arithmetic trace at the computed clock. -/
theorem observed_at_unit (P a k t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (unitAct : Γ ⊢[PRAAx] gcd P a ≐ one) :
    Γ ⊢[PRAAx] distanceBounded (trace (phase P t) P (a*k))
      (qsub (naturalPoint (part true P k)) (naturalPoint (part false P k))) one (unit t) := by
  have point (side : Bool) : Γ ⊢[PRAAx] naturalPoint (part side P (a*k)) ≐ naturalPoint (part side P k) := by
    ipra_congr (naturalPoint (var 0) : PTm 1)
      with [part_mul_unit side P a k hP unitAct] using [subst_naturalPoint]
  exact distance_congr (.eqRefl _) (qsub_congr (point true) (point false)) (.eqRefl _) (.eqRefl _)
    (TerminalVacuumRamanujanTrace.observed P (a*k) t hP)

/-- Every strictly positive exponent below the conductor gives a
sample separated from one at any precision past the separation clock. -/
theorem primitive_sample_at (p P a k t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (unitAct : Γ ⊢[PRAAx] gcd P a ≐ one) (hk : Γ ⊢[PRAAx] le one k) (small : Γ ⊢[PRAAx] lt k P)
    (sep : Γ ⊢[PRAAx] le (separationPrecision P) t) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] lower (qsub (rootSample p P (rem (a*k) P)) qone) one (separationDenominator P) := by
  let pos := Common.pos_of_one_le hP
  let r := rem (a*k) P
  have identity := (Division.div_mod_of_lt pos small).andE₂
  have miss : Γ ⊢[PRAAx] neg (dvd P k) :=
    .impI (lt_zero_absurd _ (le_congr (.eqRefl one) (identity.wk.eqSymm.eqTrans Prf.hyp0) hk.wk))
  have nozero : Γ ⊢[PRAAx] neg (r ≐ zero) :=
    .impI (miss.wk.impE (gauss pos.wk unitAct.wk Prf.hyp0))
  have live : Γ ⊢[PRAAx] le one r :=
    .orE (zero_or_succ r) (.botE _ (nozero.wk.impE Prf.hyp0)) (Order.zero_lt_of_eq_succ Prf.hyp0)
  exact root_sample_lower p P r t hP live (div_mod_at (x := a*k) pos).andE₂ sep hp

/-- The primitive phase sample at the shared Ramanujan clock. -/
theorem primitive_sample (P a k t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (unitAct : Γ ⊢[PRAAx] gcd P a ≐ one) (hk : Γ ⊢[PRAAx] le one k) (small : Γ ⊢[PRAAx] lt k P) :
    Γ ⊢[PRAAx] lower (qsub (rootSample (phase P t) P (rem (a*k) P)) qone) one (separationDenominator P) :=
  primitive_sample_at (phase P t) P a k (errorBits P t) hP unitAct hk small
    (paid P P t (le_refl P)).andE₁ (le_refl _)

#print axioms part_mul_unit
#print axioms observed_at_unit
#print axioms primitive_sample_at
#print axioms primitive_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanUnit
